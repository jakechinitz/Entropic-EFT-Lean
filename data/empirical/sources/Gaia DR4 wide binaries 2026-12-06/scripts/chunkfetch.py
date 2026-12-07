#!/usr/bin/env python3
"""Chunked ESA async TAP download over parallax ranges, with bisection when the 60 s anonymous limit aborts a job.
usage: chunkfetch.py <prefix> <cols-file> "<extra where>" <table> <edges comma list> [workers]"""
import sys, time, subprocess, os, threading, queue
prefix, colsf, extra, table, edges = sys.argv[1:6]
workers = int(sys.argv[6]) if len(sys.argv) > 6 else 2
cols = open(colsf).read().strip()
edges = [float(x) for x in edges.split(",")]
base = "https://gea.esac.esa.int/tap-server/tap/async"
def curl(*a, t=120):
    return subprocess.run(["curl","-s","-m",str(t),*a],capture_output=True,text=True).stdout
def run(lo, hi, out):
    q = f"SELECT {cols} FROM {table} WHERE parallax > {lo:.6f} AND parallax <= {hi:.6f} AND {extra}"
    for attempt in range(4):
        hdr = curl("-i","-X","POST",base,"--data-urlencode","REQUEST=doQuery","--data-urlencode","LANG=ADQL",
                   "--data-urlencode","FORMAT=csv","--data-urlencode","MAXREC=3000000","--data-urlencode","PHASE=RUN",
                   "--data-urlencode","QUERY="+q)
        loc = [l.split(None,1)[1].strip() for l in hdr.splitlines() if l.lower().startswith("location:")]
        if not loc: time.sleep(15); continue
        job = loc[-1]; t0 = time.time(); ph = ""
        while time.time()-t0 < 400:
            ph = curl(job+"/phase").strip()
            if ph in ("COMPLETED","ERROR","ABORTED"): break
            time.sleep(4)
        if ph == "COMPLETED":
            subprocess.run(["curl","-s","-L","-m","900","-o",out,job+"/results/result"])
            try:
                n = sum(1 for _ in open(out,"rb"))-1
                head = open(out).readline()
            except Exception: n = -1; head = ""
            if n >= 0 and head.startswith("source_id"): return ("ok", n)
        elif ph == "ABORTED": return ("aborted", 0)
        time.sleep(10)
    return ("fail", 0)
Q = queue.Queue(); lock = threading.Lock(); log = open(prefix+".log","a")
for i in range(len(edges)-1): Q.put((edges[i], edges[i+1]))
def work():
    while True:
        try: lo, hi = Q.get(timeout=5)
        except queue.Empty:
            if Q.unfinished_tasks == 0: return
            continue
        out = f"{prefix}_{lo:.6f}_{hi:.6f}.csv"
        if os.path.exists(out+".ok"): Q.task_done(); continue
        st, n = run(lo, hi, out)
        with lock:
            log.write(f"{lo:.6f} {hi:.6f} {st} {n}\n"); log.flush()
        if st == "ok": open(out+".ok","w").write(str(n))
        elif st == "aborted" and hi-lo > 1e-5:
            mid = (lo+hi)/2 if hi < 900 else lo*1.5
            Q.put((lo, mid)); Q.put((mid, hi))
        else:
            with lock: log.write(f"GIVEUP {lo} {hi}\n"); log.flush()
        Q.task_done()
ts = [threading.Thread(target=work) for _ in range(workers)]
[t.start() for t in ts]; [t.join() for t in ts]
log.write("ALLDONE\n"); log.close()

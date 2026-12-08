#!/usr/bin/env python3
"""ESA async TAP download in source_id (HEALPix nested) ranges, splitting a range in four when the 60 s
anonymous limit aborts the job or the row cap is hit.  Resumable through .ok files.
usage: pixfetch.py <outdir> <name> <level> <workers> "<SELECT ... FROM ... WHERE>"  (the range clause is appended)
A table alias for the range column can be given as 6th argument (default source_id)."""
import sys, time, subprocess, os, threading, queue
outdir, name, level, workers, sel = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
col = sys.argv[6] if len(sys.argv) > 6 else "source_id"
MAXREC = 3000000
base = "https://gea.esac.esa.int/tap-server/tap/async"
def curl(*a, t=120):
    return subprocess.run(["curl", "-s", "-m", str(t), *a], capture_output=True, text=True).stdout
def run(lo, hi, out):
    q = f"{sel} {'AND' if ' WHERE ' in sel else 'WHERE'} {col} BETWEEN {lo} AND {hi}"
    for attempt in range(5):
        hdr = curl("-i", "-X", "POST", base, "--data-urlencode", "REQUEST=doQuery", "--data-urlencode", "LANG=ADQL",
                   "--data-urlencode", "FORMAT=csv", "--data-urlencode", f"MAXREC={MAXREC}", "--data-urlencode", "PHASE=RUN",
                   "--data-urlencode", "QUERY=" + q)
        loc = [l.split(None, 1)[1].strip() for l in hdr.splitlines() if l.lower().startswith("location:")]
        if not loc: time.sleep(10 + 10 * attempt); continue
        job = loc[-1]; t0 = time.time(); ph = ""
        while time.time() - t0 < 300:
            ph = curl(job + "/phase").strip()
            if ph in ("COMPLETED", "ERROR", "ABORTED"): break
            time.sleep(3)
        if ph == "COMPLETED":
            subprocess.run(["curl", "-s", "-L", "-m", "900", "-o", out + ".part", job + "/results/result"])
            try:
                n = sum(1 for _ in open(out + ".part", "rb")) - 1
                head = open(out + ".part").readline()
            except Exception: n = -1; head = ""
            if n >= 0 and "source_id" in head:
                if n >= MAXREC: return ("full", n)
                os.replace(out + ".part", out); return ("ok", n)
        elif ph == "ABORTED": return ("aborted", 0)
        time.sleep(8)
    return ("fail", 0)
Q = queue.Queue(); lock = threading.Lock(); log = open(f"{outdir}/{name}.log", "a")
w = 2 ** (35 + 2 * (12 - level))
for p in range(12 * 4 ** level): Q.put((p * w, (p + 1) * w - 1))
def work():
    while True:
        try: lo, hi = Q.get(timeout=5)
        except queue.Empty:
            if Q.unfinished_tasks == 0: return
            continue
        out = f"{outdir}/{name}_{lo:020d}_{hi:020d}.csv"
        if os.path.exists(out + ".ok") or os.path.exists(out + ".split"): 
            if os.path.exists(out + ".split"):
                q4 = (hi + 1 - lo) // 4
                for k in range(4): Q.put((lo + k * q4, lo + (k + 1) * q4 - 1))
            Q.task_done(); continue
        st, n = run(lo, hi, out)
        with lock: log.write(f"{lo} {hi} {st} {n}\n"); log.flush()
        if st == "ok": open(out + ".ok", "w").write(str(n))
        elif st in ("aborted", "full") and hi - lo > 2 ** 36:
            open(out + ".split", "w").write(st)
            q4 = (hi + 1 - lo) // 4
            for k in range(4): Q.put((lo + k * q4, lo + (k + 1) * q4 - 1))
        else:
            with lock: log.write(f"GIVEUP {lo} {hi} {st}\n"); log.flush()
        Q.task_done()
ts = [threading.Thread(target=work) for _ in range(workers)]
[t.start() for t in ts]; [t.join() for t in ts]
log.write("ALLDONE\n"); log.close()

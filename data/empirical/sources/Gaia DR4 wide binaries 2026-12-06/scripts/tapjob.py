#!/usr/bin/env python3
"""Submit an ADQL query to the ESA Gaia archive (async TAP), poll, download CSV.
usage: tapjob.py out.csv "ADQL"   (prints job url, phase, rows)"""
import sys, time, subprocess, urllib.parse
out, q = sys.argv[1], sys.argv[2]
base = "https://gea.esac.esa.int/tap-server/tap/async"
def curl(*a, t=120):
    return subprocess.run(["curl","-s","-m",str(t),*a],capture_output=True,text=True).stdout
hdr = curl("-i","-X","POST",base,"--data-urlencode","REQUEST=doQuery","--data-urlencode","LANG=ADQL",
           "--data-urlencode","FORMAT=csv","--data-urlencode","MAXREC=3000000","--data-urlencode","PHASE=RUN","--data-urlencode","QUERY="+q)
loc = [l.split(None,1)[1].strip() for l in hdr.splitlines() if l.lower().startswith("location:")]
if not loc: print("NO JOB", hdr[:800]); sys.exit(1)
job = loc[-1]; print("job", job, flush=True)
t0=time.time()
while True:
    ph = curl(job+"/phase").strip()
    if ph in ("COMPLETED","ERROR","ABORTED"): break
    if time.time()-t0 > 3000: print("timeout", ph); sys.exit(2)
    time.sleep(8)
print("phase", ph, "after %.0fs"%(time.time()-t0), flush=True)
if ph != "COMPLETED":
    print(curl(job+"/error")[:1500]); sys.exit(3)
subprocess.run(["curl","-s","-L","-m","3000","-o",out,job+"/results/result"])
n = sum(1 for _ in open(out,"rb"))-1
print("rows", n, "->", out, flush=True)

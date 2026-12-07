import json, sys, time, os
from multiprocessing import Pool
import warnings; warnings.filterwarnings("ignore")
def job(cfg):
    f = f"lmcrun/{cfg['tag']}.json"
    if os.path.exists(f): return cfg["tag"], 0
    import run_lmc
    t0 = time.time(); out = run_lmc.run(cfg); out["wall"] = round(time.time() - t0, 1)
    json.dump(out, open(f, "w"), default=float); return cfg["tag"], out["wall"]
if __name__ == "__main__":
    jobs = [json.loads(l) for f in ("jobs_dr4_stock.txt", "jobs_dr4_lcdm.txt") for l in open(f) if l.strip()]
    jobs.sort(key=lambda j: (j["model"] != "stock", j["start"] < -3, j["tag"]))
    with Pool(2) as p:
        for tag, w in p.imap_unordered(job, jobs):
            open("runall.log", "a").write(f"{tag} {w}\n")
    open("runall.log", "a").write("ALLDONE\n")

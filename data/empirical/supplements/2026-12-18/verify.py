"""Run isolated copies of both studies and compare all eight numeric tables."""
import csv
import hashlib
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def compare(saved, actual):
    with saved.open(newline="") as src, actual.open(newline="") as dst:
        rows = list(csv.reader(src))
        other = list(csv.reader(dst))
    if len(rows) != len(other) or len(rows) < 2 or rows[0] != other[0]:
        raise ValueError(f"Table structure changed for {saved.name}")
    for i, (x, y) in enumerate(zip(rows[1:], other[1:]), 2):
        for j, (a, b) in enumerate(zip(x, y, strict=True), 1):
            if a == b:
                continue
            if not math.isclose(float(a), float(b), rel_tol=2e-6, abs_tol=2e-9):
                raise ValueError(f"{saved.name} row {i} column {j} differs: {a} vs {b}")
    print(f"OK {saved.name} ({len(rows)-1} rows)", flush=True)

def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    for line in (ROOT/"SHA256SUMS").read_text().splitlines():
        expected, path = line.split("  ", 1)
        if hashlib.sha256((ROOT/path).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Checksum mismatch for {path}")
    stage = Path(tempfile.mkdtemp(prefix="eft-check-"))
    print("Verified input and table checksums. Reproduction directory", stage, flush=True)
    shutil.copytree(ROOT/"inputs", stage/"inputs")
    count = 0
    for folder, scripts in [("sirens", ["compare"]), ("voids", ["voids", "check", "bounds", "lens"])]:
        dst = stage/folder
        dst.mkdir()
        for file in (ROOT/folder).iterdir():
            if file.suffix in (".npz", ".py", ".json"):
                shutil.copyfile(file, dst/file.name)
        for script in scripts:
            subprocess.run([sys.executable, "-B", script+".py"], cwd=dst, check=True)
        for file in sorted((ROOT/folder).glob("*.csv")):
            compare(file, dst/file.name)
            count += 1
    if count != 8:
        raise ValueError(f"Expected 8 tables, got {count}")
    print("All eight tables reproduced.")

if __name__ == "__main__":
    main()

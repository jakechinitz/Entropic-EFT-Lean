# Wide binaries to 300 pc: what is run (written before any shell pair velocity is computed)

Written 8 December 2026 after the shell catalogue was downloaded and before pairs were built from it.

- Sample: the 7 December DR4 sample (parallax > 5 mas) plus the shell 3.3333 < parallax <= 5 mas with the same
  star selection (G < 17, parallax S/N > 20), the same faint list rule (G >= 17, S/N > 5, here 3.1 to 4.7 mas) and
  the same non-single-star tables. The shell was fetched from the ESA archive in source-identifier ranges.
- Code and settings: `plan.json`, `wb.py`, `run_pairs.py`, `analyze.py` with the hashes of `FROZEN.txt`. No change.
- Primary result of this extension: alpha_grav with the common contamination fraction on all pairs within 300 pc.
  Reading as registered in `plan.json` (Newton-like, MOND-like, otherwise undecided).
- Also reported: the nine frozen variants on the 300 pc sample, and the shell alone (pairs with d >= 200 pc, made by
  filtering the pair table; `analyze.py` unchanged).
- Known limit carried over: no forward model of undetected companions beyond the single mixture term.
2026-12-08T13:40:28Z

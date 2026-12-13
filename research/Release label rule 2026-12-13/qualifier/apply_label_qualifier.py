"""Carry the label-definition uncertainty (+-5.3, empirical paper 05_cosmology.tex l.705-708)
to the three places the full paper quotes H0 = 69.3 +- 2.1. Exact-match, unique, backup first."""
import hashlib, json, pathlib, shutil, sys
root = pathlib.Path(sys.argv[1])
tex = root / "01 Current Papers/Full/Entropic Scalar EFT.tex"
bak = root / "01 Current Papers/Full/Previous Versions/Entropic Scalar EFT_20261213_pre_label_qualifier.tex"
dry = "--dry-run" in sys.argv
EDITS = [
 ("intro",
  r"$a_0=(1.27\pm0.04)\times10^{-10}\,\mathrm{m\,s^{-2}}$ with no fitted dark-sector parameter (Appendix~O.12).",
  r"$a_0=(1.27\pm0.04)\times10^{-10}\,\mathrm{m\,s^{-2}}$ with no fitted dark-sector parameter (Appendix~O.12). The definition of the progenitor label adds a further term that widens these uncertainties to $\pm5.3\,\mathrm{km\,s^{-1}\,Mpc^{-1}}$ and $\pm0.10\times10^{-10}\,\mathrm{m\,s^{-2}}$."),
 ("sec27",
  r"(Appendix~O.12), between the Planck-$\Lambda$CDM and Cepheid-calibrated values.",
  r"(Appendix~O.12), between the Planck-$\Lambda$CDM and Cepheid-calibrated values. The definition of the progenitor label adds a further term that widens the uncertainty to $\pm5.3\,\mathrm{km\,s^{-1}\,Mpc^{-1}}$ (Appendix~O.12)."),
 ("O12",
  r"The reionization redshift and the post-reionization gate dominate the error. Each trajectory",
  r"The reionization redshift and the post-reionization gate dominate the error. The definition of the progenitor label is a further term: in the archived run a longer label lookback moves $I_{\rm rel}$ by $+9\%$, and labelling grouped gas alone moves it by $-14\%$ to $-25\%$. A $20\%$ term in $I_{\rm rel}$ widens the uncertainty on $H_0$ to $\pm5.3\,\mathrm{km\,s^{-1}\,Mpc^{-1}}$. Each trajectory"),
]
src = (bak if "--from-backup" in sys.argv else tex).read_bytes()
before = hashlib.sha256(tex.read_bytes()).hexdigest()
s = src.decode("utf-8")
rec = []
for name, old, new in EDITS:
    n = s.count(old); assert n == 1, (name, n)
    s = s.replace(old, new); rec.append({"edit": name, "old": old, "new": new})
out = s.encode("utf-8")
print("dry" if dry else "write", len(EDITS), "edits")
if not dry:
    if not bak.exists(): shutil.copy2(tex, bak)
    tex.write_bytes(out)
    json.dump({"file": str(tex.relative_to(root)), "backup": str(bak.relative_to(root)),
               "sha256_before": before, "sha256_after": hashlib.sha256(out).hexdigest(),
               "source": "Empirical Results/05_cosmology.tex lines 705-708", "edits": rec},
              open(pathlib.Path(__file__).with_name("change_record.json"), "w"), indent=1)

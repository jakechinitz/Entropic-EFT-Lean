"""Tests decided by published values (plan sections 2 to 7). Every input value is listed with its source."""
import numpy as np, json
out = {}
# 2. Hubble constant
h0dn = (73.50, 0.81)          # H0DN community consensus, A&A 708, A166 (2026)
preds = {'homogeneous mode (registered)': (69.4, 0.6), 'baryon density, no fitted dark-sector parameter': (69.3, 2.1), 'frozen release fit': (68.42, 0.0), 'Planck LCDM (reference)': (67.4, 0.5)}
out['H0'] = {k: dict(pred=v, diff=round(h0dn[0] - v[0], 2), sigma=round((h0dn[0] - v[0]) / np.hypot(h0dn[1], v[1]), 2)) for k, v in preds.items()}
out['H0']['registered_rule'] = 'a local value of 73 or above with an uncertainty of 1 km/s/Mpc excludes the mode together with the abundance tie at three standard deviations'
out['H0']['rule_met'] = bool(h0dn[0] >= 73 and h0dn[1] <= 1.0)
# 3. constants
mt = 1776.9188
out['tau_mass'] = {'PDG 2025/2026 1776.93 +- 0.09': round((1776.93 - mt) / 0.09, 2), 'HFLAV 1776.94 +- 0.09': round((1776.94 - mt) / 0.09, 2), 'rule': '|D| <= 2s agreement'}
out['muon_ratio'] = {'CODATA 206.7682827(46)': round((206.7682827 - 206.768280237) / 0.0000046, 2)}
Gs = 6.6742891e-11
out['G'] = {'CODATA 2022 6.67430(15)': round((6.67430e-11 - Gs) / 0.00015e-11, 2), 'NIST 2026 6.67387(38) (value from the registration)': round((6.67387e-11 - Gs) / 0.00038e-11, 2)}
# 4. E_G
def eg_lcdm(z, om=0.3153): omz = om * (1 + z) ** 3 / (om * (1 + z) ** 3 + 1 - om); return om / omz ** 0.55
out['EG_BOSS'] = {'z=0.555 pred 0.3862 vs ACT+Planck 0.34 +- 0.05': round((0.34 - 0.3862) / 0.05, 2), 'z=0.316 pred 0.4375 vs ACT+Planck 0.43 +0.11 -0.09': round((0.43 - 0.4375) / 0.10, 2),
                  'z=0.555 vs ACT only 0.31 +0.06 -0.05': round((0.31 - 0.3862) / 0.06, 2), 'z=0.316 vs ACT only 0.49 +0.14 -0.11': round((0.49 - 0.4375) / 0.11, 2)}
ratio = np.mean([0.4375 / eg_lcdm(0.316), 0.3862 / eg_lcdm(0.555)])
z = np.array([0.15, 0.25, 0.35, 0.5, 0.7, 0.95])
desi = {'KiDS-1000': ([0.368, 0.525, 0.447, 0.335, 0.287, 0.348], [0.192, 0.174, 0.143, 0.068, 0.064, 0.149]),
        'DES-Y3': ([0.438, 0.587, 0.516, 0.253, 0.393, 0.218], [0.196, 0.184, 0.157, 0.055, 0.073, 0.123]),
        'HSC-Y3': ([0.568, 0.431, 0.561, 0.381, 0.345, 0.352], [0.225, 0.153, 0.167, 0.070, 0.055, 0.068])}
out['EG_DESI'] = {'theory_over_LCDM_ratio_from_the_two_computed_redshifts': round(float(ratio), 4), 'LCDM_Planck_at_z': np.round(eg_lcdm(z), 3).tolist(), 'theory_at_z': np.round(ratio * eg_lcdm(z), 3).tolist()}
for k, (v, e) in desi.items():
    v, e = np.array(v), np.array(e)
    out['EG_DESI'][k] = dict(chi2_theory=round(float((((v - ratio * eg_lcdm(z)) / e) ** 2).sum()), 2), chi2_LCDM_Planck=round(float((((v - eg_lcdm(z)) / e) ** 2).sum()), 2), published_chi2_LCDM={'KiDS-1000': 4.4, 'DES-Y3': 10.8, 'HSC-Y3': 1.4}[k])
# 5. optical depth
out['tau_reio'] = {'frozen 0.0587 vs reionization-history 0.0552 +0.0075 -0.0049': round((0.0587 - 0.0552) / 0.0075, 2), 'vs Planck lowE 0.0544 +- 0.0073': round((0.0587 - 0.0544) / 0.0073, 2)}
# 6. acceleration scale
a0 = 1.2307; slope = a0 * 1.5 * 0.315
out['a0_lowz_slope'] = dict(predicted=round(slope, 3), MIGHTEE=(4.47, 1.88), sigma_from_law=round((4.47 - slope) / 1.88, 2), sigma_from_constant=round(4.47 / 1.88, 2))
out['a0_amplitude_Alcock'] = {'A = 1.40 +- 0.03 vs eps c H0 (67.4) 1.2307': dict(stat_sigma=round((1.40 - 1.2307) / 0.03, 1), with_20pct_mass_calibration=round((1.40 - 1.2307) / np.hypot(0.03, 0.2 * 1.2307), 2)),
                              'vs 1.2494 (68.42)': dict(stat_sigma=round((1.40 - 1.2494) / 0.03, 1), with_20pct_mass_calibration=round((1.40 - 1.2494) / np.hypot(0.03, 0.2 * 1.2494), 2)),
                              'free exponent 0.78 +- 0.15 vs Hubble tracking 1.10': round((0.78 - 1.10) / 0.15, 2)}
# 7. tidal dwarfs (Lelli et al. 2015, tables 7 to 9)
tdg = {'NGC 5291N': (1.5, 0.7, 45, 62), 'NGC 5291S': (1.3, 0.5, 35, 54), 'NGC 5291SW': (1.2, 0.7, 28, 46), 'NGC 7252E': (0.9, 0.6, 18, 30), 'NGC 7252NW': (1.0, 0.6, 21, 41), 'VCC 2062': (1.0, 0.9, 16, 27)}
def chi(names, m, s): return round(float(sum(((tdg[n][0] - m) ** 2) / (tdg[n][1] ** 2 + s ** 2) for n in names)), 2)
new = ['NGC 7252E', 'NGC 7252NW', 'VCC 2062']; allsix = list(tdg)
w = np.array([1 / tdg[n][1] ** 2 for n in new]); mean_new = float(sum(w * np.array([tdg[n][0] for n in new])) / w.sum())
w6 = np.array([1 / tdg[n][1] ** 2 for n in allsix]); mean6 = float(sum(w6 * np.array([tdg[n][0] for n in allsix])) / w6.sum())
out['tidal_dwarfs'] = dict(new_three=dict(inherited_1p75=chi(new, 1.75, 0.25), separate_4p25=chi(new, 4.25, 0.65), newtonian=chi(new, 1.0, 0.0), weighted_mean=(round(mean_new, 2), round(float(w.sum() ** -0.5), 2))),
                           all_six=dict(inherited_1p75=chi(allsix, 1.75, 0.25), separate_4p25=chi(allsix, 4.25, 0.65), newtonian=chi(allsix, 1.0, 0.0), weighted_mean=(round(mean6, 2), round(float(w6.sum() ** -0.5), 2))),
                           mond_efe_mass_boost={n: round((tdg[n][3] / (tdg[n][2] / np.sqrt(tdg[n][0]))) ** 2, 2) for n in allsix})
json.dump(out, open('literature_tests.json', 'w'), indent=1)
print(json.dumps(out, indent=1))

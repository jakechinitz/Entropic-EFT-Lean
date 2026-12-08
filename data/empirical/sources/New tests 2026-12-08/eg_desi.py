"""E_G of the release model (fitted mixing time, matched-likelihood best fit) and of LCDM at the DESI and BOSS redshifts.
Same definition as cosmology_final.py of 23 October: E_G = -2 Weyl / (3 (H0/c)^2 (1+z) v_baryon), median over
0.005 < k < 0.15 /Mpc, linear theory.  Uses the harness model construction unchanged (camb.get_results is wrapped
only to keep the results object)."""
import sys, json, numpy as np
sys.argv = ['eg', 'GEO', 'sn=dovekie', 'off=0', 'mnu=0.06', 'tau=fp', 'cal=free']
import harness_de as H
keep = {}
_gr = H.camb.get_results
def wrapped(pars):
    r = _gr(pars); keep['pars'] = pars; keep['r'] = r; return r
H.camb.get_results = wrapped
base = 'mnu0.06_taufp_calfree_AL0.979_acc0'
zs = np.array([0.15, 0.25, 0.316, 0.35, 0.5, 0.555, 0.7, 0.95])
ks = np.geomspace(.005, .15, 30)
out = {'z': zs.tolist()}
for model in ('GEO', 'LCDM'):
    H.MODEL = model
    p = json.load(open(f'run/{model}_sndovekie_off0_{base}.json'))['params']
    H.evaluate(p)
    pars, r = keep['pars'], keep['r']
    ev = r.get_redshift_evolution(ks, zs, ['Weyl', 'v_newtonian_baryon', 'delta_baryon', 'delta_tot'])
    eg = -2 * ev[:, :, 0] / (3 * (pars.H0 / 299792.458) ** 2 * (1 + zs)[None, :] * ev[:, :, 1])
    out[model] = dict(H0=float(pars.H0), EG=np.median(eg, 0).tolist(), spread=(eg.max(0) - eg.min(0)).tolist())
    print(model, 'H0 %.2f' % pars.H0, np.round(np.median(eg, 0), 4), 'k-spread', np.round(eg.max(0) - eg.min(0), 4))
out['ratio'] = (np.array(out['GEO']['EG']) / np.array(out['LCDM']['EG'])).tolist()
print('ratio', np.round(out['ratio'], 4))
z6 = [0, 1, 3, 4, 6, 7]
desi = {'KiDS-1000': ([0.368, 0.525, 0.447, 0.335, 0.287, 0.348], [0.192, 0.174, 0.143, 0.068, 0.064, 0.149]),
        'DES-Y3': ([0.438, 0.587, 0.516, 0.253, 0.393, 0.218], [0.196, 0.184, 0.157, 0.055, 0.073, 0.123]),
        'HSC-Y3': ([0.568, 0.431, 0.561, 0.381, 0.345, 0.352], [0.225, 0.153, 0.167, 0.070, 0.055, 0.068])}
out['DESI_DR1'] = {}
for k, (v, e) in desi.items():
    v, e = np.array(v), np.array(e)
    c = {m: float((((v - np.array(out[m]['EG'])[z6]) / e) ** 2).sum()) for m in ('GEO', 'LCDM')}
    out['DESI_DR1'][k] = c; print(k, 'chi2 (6 points, diagonal errors): release %.2f, LCDM %.2f' % (c['GEO'], c['LCDM']))
tot = {m: sum(out['DESI_DR1'][k][m] for k in desi) for m in ('GEO', 'LCDM')}; out['DESI_DR1']['sum_18_points'] = tot; print('sum', tot)
b = {'z=0.316 ACT+Planck x BOSS 0.43 +0.11 -0.09': (2, 0.43, 0.10), 'z=0.555 ACT+Planck x BOSS 0.34 +- 0.05': (5, 0.34, 0.05)}
out['BOSS'] = {k: {m: round((v - out[m]['EG'][i]) / e, 2) for m in ('GEO', 'LCDM')} for k, (i, v, e) in b.items()}; print(out['BOSS'])
json.dump(out, open('/mnt/user-data/outputs/newtests/eg_desi.json', 'w'), indent=1)

"""Numerical and initialization sensitivity. Scales are in comoving Mpc/h."""
from voids import *
from scipy.integrate import simpson
from scipy.special import spherical_jn

def rarity(seed,b,ai):
    # Approximate amplitude under a Gaussian linear spectrum. No abundance
    # claim. Use z=30 before significant release and extrapolate to ai.
    with np.load(DATA/'weyl.npz') as f:
        k=f['kh']
        z=f['z']
        pk=f['weyl_power'][np.nonzero(z==30)[0][0]]
    mat=WB+B
    aeq=WR/mat
    fac=1.5*(100/299792.458)**2*mat*31
    growth=(ai+2*aeq/3)/(1/31+2*aeq/3)
    # kh is k/h, P is in h-scaled volume units. The Weyl field uses k in 1/Mpc.
    dp=k**3*pk/fac**2*growth**2/(2*np.pi**2)
    ln=PchipInterpolator(np.log(k),np.log(dp))
    q=np.linspace(np.log(k[0]),np.log(100),12001)
    rows=[]
    for R in [10,20,30,50]:
        RL=R*b**(1/3)
        x=RL*np.exp(q)
        win=3*spherical_jn(1,x)/x
        def sigma(slope):
            mask=q<=np.log(k[-1])
            y=np.exp(ln(np.minimum(q,np.log(k[-1]))))*win**2
            if slope is None: y[~mask]=0.
            else: y[~mask]*=np.exp(slope*(q[~mask]-np.log(k[-1])))
            return np.sqrt(simpson(y,x=q))
        cut,flat,steep=map(sigma,(None,0.,1.))
        rows.append(dict(ai=ai,seed=seed,R=R,RL=RL,sigma_cut=cut,sigma_flat=flat,
                         sigma_rising=steep,seed_over_rms_flat=abs(seed)/flat,
                         seed_over_rms_rising=abs(seed)/steep))
    return rows

if __name__=='__main__':
    bg=background()
    A=json.loads((DATA/'reference.json').read_text())
    ref=next(d for d in A['patches'] if d['initial_delta']==-.1)
    assert abs(bg[2]-A['selected_energy_floor'])<1e-10
    G,info,edge=solve(0,True,bg)
    d=G('seed',-.1)
    for key,col in [('b','today_baryon_contrast'),('c','today_current_over_background_stock')]:
        print('archived patch',key,d[key],ref[col],flush=True)
        assert abs(d[key]-ref[col])<2e-6
    rr=rarity(edge['seed'],edge['b'],.01)
    results=[]
    for name,opts in [('standard',{}),('fine',dict(N=2048,nseed=1600)),
                      ('homogeneous radiation',dict(rad_local=False)),('later start',dict(ai=.02)),
                      ('earlier start',dict(ai=.005))]:
        e,rows=compare(0,background(320000) if name=='fine' else bg,**opts)
        if 'ai' in opts: rr+=rarity(e['edge_seed'],e['edge_b'],opts['ai'])
        result=dict(test=name,seed=e['edge_seed'],onset=e['edge_m'],
                    dv20=rows[2]['extra_km_s'],dv40=rows[3]['extra_km_s'],
                    enrichment20=rows[2]['baryon_enrichment_pct'])
        print(result,flush=True)
        results.append(result)
    write('checks.csv',results)
    write('seed_scale.csv',rr)
    for d in rr[:4]:print('R, seed/rms',d['R'],d['seed_over_rms_flat'],d['seed_over_rms_rising'])

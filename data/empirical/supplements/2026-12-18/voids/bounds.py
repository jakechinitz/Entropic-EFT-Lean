"""Necessary condition for first contact, independent of a spherical solution."""
from voids import *

def limits():
    survival,potential,K=background()
    rows=[]
    # The homogeneous solution must stay cold today. This upper limit on K
    # is necessary even if another epoch were to impose a stricter bound.
    upper=float(potential(0)+B*survival(0)/3)
    for z in [0,.25,.5,.57,1,1.5,2]:
        x=np.linspace(np.log(.01),-np.log1p(z),20001)
        S=survival(x)
        V=potential(x)
        row=dict(z=z)
        for label,k in [('chosen',K),('cold_today_limit',upper)]:
            ell=3*(k-V)*np.exp(3*x)/(B*S)
            b=1-S+S*ell
            m=(WB*b+B*S*ell)/(WB+B*S)
            row[label+'_K']=k
            row[label+'_C']=ell[-1]
            row[label+'_b_max']=np.max(b)
            row[label+'_m_max']=np.max(m)
        rows.append(row)
        print(z,*[round(v,5) for v in list(row.values())[1:]])
    write('bounds.csv',rows)

if __name__=='__main__': limits()

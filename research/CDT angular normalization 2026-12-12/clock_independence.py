"""Measure-independent clock tests at the published finite reference scale."""
import sys
sys.dont_write_bytecode=True
from clock_bounds import sf,oriented,sym
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
import json, math
import numpy as np
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
    import measure_test as mt
assert mt.sf.slabs==sf.slabs
orb=json.loads((mt.op/'joint_orbital_clock_results.json').read_bytes())
half=orb['selected_reference_interval_in_ticks']/2
gap=sf.ref['parameters']['epsilon']
assert abs(half-sf.ref['parameters']['tetra_edge']*math.sqrt(7+3/8))<1e-13
print('half reference interval',half,'electron gap',gap)
for key in ['length_E','tau_L']:
    Y=np.array([r[key] for r in sf.rows])
    avg=np.array([np.mean(Y[I],axis=0) for I in oriented.values()])
    print(key,'range of label-symmetric means',avg.min(axis=0),avg.max(axis=0))
    assert np.max(avg)<half
    if key=='length_E':
        assert np.max(Y)<half
    for j in range(2):
        d=sum(F(str(sf.rows[i][key][j]))*mt.score[i] for i in mt.I)/(793*len(mt.I))
        print('22 class mean derivative',key,j,float(d),'exact decimal input',d)
        assert d
    for step in [-.1,0,.1]:
        t=mt.zero
        for i in range(1,11): t=mt.step(step*i/10,t)
        logits=mt.logs+mt.X@t
        probs=np.exp(logits-max(logits));probs/=probs.sum()
        m=probs@Y
        C=(Y-m).T@(probs[:,None]*(Y-m))
        print(key,'parameter',step,'means',m,'mixed covariance',C[0,1])
        if key=='length_E':
            # Exact direct evaluations require precision far beyond doubles.
            with localcontext() as ctx:
                ctx.prec=85
                e=D(str(gap))
                w=list(map(lambda x:D(str(x)),probs))
                W=sum(w)
                def logz(a,b):
                    return (sum(wi*(-e*(a*D(str(x))+b*D(str(y)))).exp()
                                for wi,(x,y) in zip(w,Y))/W).ln()
                c=logz(1,1)-logz(1,0)-logz(0,1)
                sem=logz(2,0)-2*logz(1,0)
                assert abs(float(c/e**2)-C[0,1])<1e-13
                assert abs(float(sem/e**2)-C[0,0])<1e-13
                print('connected native log %.10e; same-path scalar semigroup log gap %.10e'%(float(c),float(sem)))
print('PASS')

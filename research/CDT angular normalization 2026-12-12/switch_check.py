"""Re-use the manuscript's four-port Fock frames. No simulation, no file writes.
Run with python -B switch_check.py. Requires NumPy and SciPy.
"""
import sys
from itertools import combinations
from pathlib import Path
from math import log, pi
sys.dont_write_bytecode = True
root=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(root/'Matter sector'/'chain_clock_2026-10-13'/'unified_micro_model'))
from graph_frame import frame
import numpy as np

graphs=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
cuts=[(0,1),(0,2),(0,3)]
def matricize(v,cut):
    # Fermionic permutation into left-then-right mode order, least significant mode first.
    order=cut+tuple(i for i in range(4) if i not in cut)
    M=np.zeros((4,4),complex)
    for state,amp in enumerate(v):
        occupied=[i for i in order if (state>>i)&1]
        sign=(-1)**sum(i>j for i,j in combinations(occupied,2))
        bits=[(state>>i)&1 for i in order]
        M[bits[0]+2*bits[1],bits[2]+2*bits[3]]=sign*amp
    return M

vac=[frame(g)[:,3] for g in graphs]
n=np.array([[sum((i in C)!=(j in C) for i,j in g) for C in cuts] for g in graphs])
assert np.array_equal(n,2*(1-np.eye(3,dtype=int)))
p=np.array([.37,.63]) # logical weights from graph_frame.main()
rows=[]
for g,v in enumerate(vac):
    row=[]
    for c,C in enumerate(cuts):
        M=matricize(v,C)
        D=M@M.conj().T
        vals=np.linalg.eigvalsh(D)
        vals=vals[vals>1e-12]
        assert len(vals)==2**n[g,c]
        assert np.allclose(vals,1/len(vals),rtol=0,atol=2e-15)
        row.append(vals.sum())
    rows.append(row)
raw=np.array(rows)
print('crossing counts\n',n)
print('maximum unmeasured trace error',np.max(np.abs(raw-1)))
A=p[:,None]*raw[:2,:2]
P=A/A.sum(axis=0)
assert np.allclose(P[0],p[0],rtol=0,atol=1e-14)
# A common factor per graph and a common factor per cut cancel.
# Multiplying each crossing by z moves the cross ratio by z^4.
def infer(A):
    return ((A[0,1]*A[1,0])/(A[0,0]*A[1,1]))**.25
assert abs(infer(A*np.array([[1.5],[.9]])*np.array([[.2,2.3]]))-1)<1e-14
z=infer(A)
k=z/2
print('one-turn factor inferred with the common angular identification', k)
print('angular rate',-log(k)/(2*pi))
print('rate relative to canonical, P(graph 0|cut 0), P(graph 0|cut 1), absolute difference')
for f in [.8,.9,1,1.1,1.2]:
    candidate=k**f
    trace=2*candidate
    # Separate angular experiment. No angle was used in the Fock calculation.
    predicted=p[:,None]*trace**n[:2,:2]
    probs=predicted/predicted.sum(axis=0)
    gap=abs(probs[0,0]-probs[0,1])
    print(f,*probs[0],gap)
    assert (gap<1e-13)==(f==1)
    assert abs(infer(predicted)-trace)<1e-14
    # Every normalized single-sector replica is blind to this rate.
    for r in (1,2,3,5):
        normalized=2*candidate**r / trace**r
        assert abs(normalized-2**(1-r))<1e-14
    # A genuine joint graph/cut adjustment defeats the inference.
    corrected=predicted*(1/trace)**n[:2,:2]
    assert np.allclose(corrected,p[:,None],rtol=0,atol=1e-14)
    # Partition the compensator between both sides of a seam.
    half=trace**(-.5)*candidate**.5
    assert abs(2*half**2-1)<1e-14
print('PASS including hidden per-crossing compensation and fixed-sector controls')

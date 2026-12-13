"""Hold the two barycentric profiles fixed and vary only the starting tetrahedra.
Use the original intrinsic propagator. No sampled geometries or persistent caches."""
import sys
sys.dont_write_bytecode=True
from clock_bounds import sf,reps,oriented,sym,bounds,moment
sys.path.insert(0,str(sf.clock))
import marked_clock as mc
import numpy as np
from fractions import Fraction as F
from itertools import combinations
rng=np.random.default_rng
profiles=[rng(2026101600+i).dirichlet(np.ones(4)*2) for i in (0,2)]
tet=list(combinations(range(5),4))
Y=np.empty((1920,2,5,2))
npaths=0
for idx,O in reps.items():
    g=mc.OpenComplex(sf.slabs[idx])
    # Each permutation of the boundary induces a permutation of the ordered
    # barycentric data. Trace once for each distinct physical seed.
    cache={}
    for j,p in O.items():
        for t,f in enumerate(tet):
            mapped=[p[v] for v in f]
            ti=tet.index(tuple(sorted(mapped)))
            ix=tuple(sorted(range(4),key=lambda k:mapped[k]))
            for mark,b in enumerate(profiles):
                key=t,ix,mark
                if key not in cache:
                    s,w,v,B=g.seed(t,rng(2026101600))
                    assert tuple(g.simplices[s][:4])==f
                    w[list(ix)]=b
                    tr=g.center((s,w,v,B),1.)
                    cache[key]=[g.edge*tr['proper_E'],g.edge*tr['proper_L']]
                    npaths+=1
                Y[j,mark,ti]=cache[key]
assert npaths==16*5*24*2
print('physical seed traces',npaths)
for j in [0,19,221,963,1919]:
    g=mc.OpenComplex(sf.slabs[j])
    for mark,source in enumerate((0,2)):
        for i in range(5):
            tr=g.center(g.seed(i,rng(2026101600+source)),1.)
            assert np.max(np.abs(Y[j,mark,i]-g.edge*np.array([tr['proper_E'],tr['proper_L']])))<1e-10
print('direct spot checks: all five starting tetrahedra for both profiles on five slabs')
for a,field in enumerate(['length_E','tau_L']):
    err=np.max(np.abs(np.array([r[field] for r in sf.rows])-Y[:,[0,1],[0,2],a]))
    print('archived check',field,err)
    assert err<1e-10
    # Check the post hoc alternate preparation on the exact binary float data.
    new={k:moment([(F(float(Y[j,0,4,a])),F(float(Y[j,1,2,a]))) for j in I])
         for k,I in sym.items()}
    lo_alt,hi_alt,_=bounds(new)
    assert lo_alt[0]>F(8,10000)
    print('alternate (4,2) exact-on-input extrema',float(lo_alt[0]),float(hi_alt[0]))
    logs=np.array([r['log_weight'] for r in sf.rows])
    p=np.exp(logs-logs.max());p/=p.sum()
    x,y=Y[:,0,:,a],Y[:,1,:,a]
    cov=(x-p@x).T@(p[:,None]*(y-p@y))
    for name,g in [('labels',oriented),('labels+reflection',sym)]:
        best,worst=[],[]
        for i in range(5):
            for j in range(5):
                mm={k:moment(list(zip(x[I,i],y[I,j]))) for k,I in g.items()}
                lo,hi,ker=bounds(mm)
                best.append((lo[0],hi[0],i,j))
        for label,diag in [('same',True),('distinct',False)]:
            r=[(l,h,i,j) for l,h,i,j in best if (i==j)==diag]
            print(field,name,label,'all starts and mixtures range',min(t[0] for t in r),max(t[1] for t in r),
                  'strict neg',sum(t[1]<0 for t in r),'strict pos',sum(t[0]>0 for t in r),'of',len(r))
        print('positive/negative examples',[(i,j,round(lo,11),round(hi,11)) for lo,hi,i,j in best if (i,j) in ((0,2),(4,2),(4,0),(4,1))])
        # Each profile assigned uniformly to one of the five tetrahedra
        # and one of the 24 orders of its own barycentric coordinates,
        # with independently randomized vertex orders for the two marks.
        for protocol in ['distinct','independent','same']:
            mm={}
            for k,I in g.items():
                moments=[]
                for idx,O in reps.items():
                    if idx not in I: continue
                    # Pull back each label permutation to the original
                    # ordered tetrahedron, then average all 24 orders there.
                    u=np.empty((2,5))
                    for i,f in enumerate(tet):
                        vals=np.array([Y[j,:,tet.index(tuple(sorted(perm[v] for v in f))),a]
                                       for j,perm in O.items()])
                        u[:,i]=vals.mean(axis=0)
                    z=u.mean(axis=1)
                    same=np.mean(u[0]*u[1])
                    cross={'same':same,'independent':z[0]*z[1],
                           'distinct':(5*z[0]*z[1]-same)/4}[protocol]
                    moments.append([*z,cross])
                xx,yy,xy=np.mean(moments,axis=0)
                mm[k]=(xx,yy,xy-xx*yy)
            lo,hi,_=bounds(mm)
            print('independent corner permutations',protocol,'range',lo[0],hi[0])
    print('original weights by starting tetrahedra, rows and columns 0..4')
    print(np.round(cov,9))
    print('average of conditional covariances',cov.trace()/5,(cov.sum()-cov.trace())/20)
    # Independent draws versus draws conditioned on distinct tetrahedra.
    u=x.mean(axis=1);v=y.mean(axis=1)
    shared=(p@((u-p@u)*(v-p@v)))
    within=p@((x*y).mean(axis=1)-u*v)
    print('random starts: independent, same, distinct',shared,shared+within,shared-within/4)
    print('within-history contribution to distinct-case',-within/4)
print('PASS')

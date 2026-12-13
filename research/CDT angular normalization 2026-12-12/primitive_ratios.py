"""Open, fixed-endpoint CDT comparisons from primitive packets and closed binary trace loops.
No Regge logweight, angular rate, target sums or simulation trajectories are used.
"""
import sys,os,hashlib
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,permutations
from math import prod
sys.dont_write_bytecode=True
for key in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
from slab_classes import cb,root,features6
patch=root/'causal_primitive_realization_2026-10-16'
sys.path.insert(0,str(patch))
from slab_realization import coherent_tetra
import numpy as np

def fs(h,k):return Counter(f for c in h for f in combinations(c,k))
def times(f):return tuple(v[0] for v in f)
def kind(f):
    t=times(f);return 0 if t[0]==t[-1] else t.count(t[0])
def boundary(h):
    f=fs(h,4)
    assert set(f.values())=={1,2}
    b=frozenset(x for x,y in f.items() if y==1)
    assert all(kind(x)==0 for x in b)
    return b

def inventory(h):
    b=boundary(h)
    tet=fs(h,4);hinge=fs(h,3)
    bd=set(fs(b,3))
    # Close each interior triangle by following the link polygon in the dual.
    links=defaultdict(list)
    for c in h:
        assert c==tuple(sorted(c)) and len(set(c))==5 and c[-1][0]-c[0][0]==1
        for t in combinations(c,3): links[t].append(tuple(sorted(set(c)-set(t))))
    loops=Counter()
    for tri,edges in links.items():
        graph=defaultdict(set)
        for x,y in edges:graph[x].add(y);graph[y].add(x)
        seen={edges[0][0]}
        for _ in range(len(edges)):seen.update(set().union(*(graph[x] for x in seen)))
        assert len(seen)==len(graph)
        deg=sorted(map(len,graph.values()))
        assert deg==([1,1]+[2]*(len(graph)-2) if tri in bd else [2]*len(graph))
        if tri not in bd:loops['mixed' if kind(tri) else 'spatial']+=1
    internal=Counter(kind(f) for f,k in tet.items() if k==2)
    simplices=Counter(kind(c) for c in h)
    spatial={v[0] for c in h for v in c}
    assert len(spatial) in (2,3)
    return dict(V=len(fs(h,1)),edges=len(fs(h,2)),oriented=simplices,internal=internal,loops=loops)

def one_slab():
    old=frozenset(tuple(v if v<5 else v+1 for v in s) for s in cb.host.staircase())
    choices={}
    for h in cb.neighbours(old):
        one,two=old-h
        face=tuple(sorted(set(one)&set(two)))
        choices[face]=h
    pair=[choices[f] for f in [(0,1,8,10),(0,1,8,9)]]
    d=[18,26,-146,102,-70,793,0]
    rows=[]
    for h in pair:
        assert set(fs(h,2))-set(fs(old,2))=={(2,7)}
        m,e=map(dict,features6(h))
        row=[m.get(i,0) for i in range(3,9)]+[e.get(10,0)]
        print('profile',row,'previous tangent numerator',sum(x*y for x,y in zip(d,row)))
        rows.append(row)
    assert [x-y for x,y in zip(*rows)]==[0,1,-2,1,0,0,1]
    return [frozenset(tuple(divmod(v,6) for v in c) for c in h) for h in pair]

def open_prism():
    # Join C6 and C4. B0 and B1 bracket all A-vertices in the staircase order.
    a=list(range(1,7));b=[0,7,8,9]
    h=set()
    for i in range(6):
        for j in range(4):
            f=sorted([a[i-1],a[i],b[j-1],b[j]])
            for t in [0,1]:
                for k in range(4):
                    h.add(tuple([(t,v) for v in f[:k+1]]+[(t+1,v) for v in f[k:]]))
    assert len(h)==192
    return h

def replace(h,A,B,apices):
    # A * boundary(B) * link -> boundary(A) * B * link on the middle slice.
    A=set(A);B=set(B)
    assert not any(B<=set(s) for s in h)
    old={s for s in h if A<=set(s)}
    expected={tuple(sorted(A|(B-{b})|{p})) for b in B for p in apices}
    assert old==expected
    new={tuple(sorted((A-{a})|B|{p})) for a in A for p in apices}
    assert not (new&h) and len(new)==2*len(A)
    assert fs(old,4).keys()!=fs(new,4).keys()
    assert {f for f,n in fs(old,4).items() if n==1}=={f for f,n in fs(new,4).items() if n==1}
    return (h-old)|new

def two_slabs():
    seed=open_prism()
    apices=[(0,0),(2,7)]
    A=replace(seed,[(1,k) for k in (0,1,2,7)],[(1,10)],apices)
    B=seed
    for vertex in (1,3,5):
        B=replace(B,[(1,k) for k in (0,vertex,7)],[(1,vertex+1),(1,6 if vertex==1 else vertex-1)],apices)
    for h in (A,B):
        assert boundary(h)==boundary(seed)
        # Unique adjacency to the two labelled boundaries fixes each inner vertex.
        edges=set(fs(h,2))
        neighbors=[tuple(sorted(y for e in edges if x in e for y in e if y[0]!=1))
                   for (x,) in fs(h,1) if x[0]==1]
        assert len(neighbors)==len(set(neighbors))
    return A,B

def compare(pair,packets,expected):
    x,y=pair
    assert boundary(x)==boundary(y)
    inv=[inventory(h) for h in pair]
    for row in inv: print(row)
    assert inv[0]['oriented']==inv[1]['oriented'] and inv[0]['internal']==inv[1]['internal']
    assert inv[0]['loops']['spatial']==inv[1]['loops']['spatial']
    # Contract actual paired-code vectors on all internal tetrahedra.
    norm=[prod(np.vdot(packets[kind(f)],packets[kind(f)]).real for f,n in fs(h,4).items() if n==2) for h in pair]
    print('inner packet factors',norm)
    assert abs(norm[0]/norm[1]-1)<1e-12
    # Scalar simplex and wedge factors are common monomials, independent of their values.
    # At a mixed interior triangle each of the three rails closes one ordinary binary trace.
    loops=[r['loops']['spatial']+3*r['loops']['mixed'] for r in inv]
    dim=int(np.trace(np.eye(2,dtype=int)))
    ratio=dim**(loops[0]-loops[1])
    print('ordinary binary loops',loops,'conditional amplitude ratio',ratio)
    assert ratio==expected
    # Explicit competing transition rule: an independent factor of 2 per added interior vertex.
    print('with separate vertex factor 2',ratio*2**(inv[0]['V']-inv[1]['V']))

if __name__=='__main__':
    for name in ('connected_patch.npz','cycle_patch.npz'):
        print(name,hashlib.sha256((patch/name).read_bytes()).hexdigest())
    packets={}
    for k in range(4):
        shape=coherent_tetra([0]*k+[1]*(4-k))
        packets[k]=shape['fine']
        print('packet',k,'dim',len(packets[k]),'norm squared',shape['norm'])
        assert abs(shape['norm']-1)<1e-12
    compare(one_slab(),packets,1)
    compare(two_slabs(),packets,64)
    print('PASS')

"""Check the Wilson weights and the six-ordering, five-link regulator in Appendix I."""
from itertools import permutations
from shells import shells
from response import np,d,axis,pol,hops,report,evaluate,test

def improved(r):
    paths,T=hops(r)
    output=[]; coeff=[]
    for p,t in zip(paths,T):
        nearest=not np.any(p[1])
        output.append(np.pad(p,((0,3),(0,0))))
        coeff.append(t*.75 if nearest else t)
        if nearest:
            j=p[0]
            others=d[(d!=j).any(axis=1)]
            area=[]
            for a,b,c in permutations(others):
                path=np.array([a,-j,b,-j,c])
                assert np.array_equal(path.sum(axis=0),-3*j)
                area.append(np.cross(path.cumsum(axis=0),path).sum(axis=0))
                output.append(path)
                coeff.append(-t/72)
            assert not np.any(np.sum(area,axis=0))
    return np.array(output),np.array(coeff)

def point(k,w,m,r,model,scale=.18,unit=axis,e=pol):
    ze,zb=report(k,m,r,step=m*scale,unit=unit,e=e,weight=w,model=model)
    print(f'{model.__name__} r/t={r:.7f} c/v={np.sqrt(3*zb/ze):.7f} mismatch={ze-3*zb:.7f}',flush=True)
    return ze,zb

rw=(.2683/.75,.2732/.75,np.sqrt(27/320)/.75)

def cross_checks():
    x,y=np.eye(3)[:2]
    m=.003
    k,w=shells(m,5)
    for r in (.305,.309):
        point(k,w,m,r,hops,.24,x,y)
    k,w=shells(m,4)
    for r in (.20,.25):
        point(k,w,m,r,improved)
    for m in [.003,.03,.0003]:
        k,w=shells(m,4)
        point(k,w,m,.3071,hops,.28,axis,pol)
        if m==.003:
            point(k,w,m,.223,improved,.24,x,y)
            point(k,w,m,rw[0],improved,.24,x,y)
            g=evaluate(k,m,rw[0],[axis*.003],axis,False,w,improved)
            print('longitudinal Z residual', (g[1,:2]-g[0,:2]).sum()/.003**2)

if __name__=='__main__':
    test()
    m=.003
    k,w=shells(m,4)
    for r in (.1,.2,.3,rw[0],rw[-1]):
        point(k,w,m,r,hops)
    for r in rw:
        point(k,w,m,r,improved)
    cross_checks()

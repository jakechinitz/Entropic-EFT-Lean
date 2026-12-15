from shells import run, np, axis
from response import report, grid

if __name__=="__main__":
    x,y=np.eye(3)[:2]
    print("Shifted periodic grid, Cartesian probe, half step")
    A=report(grid(48,.5),step=.02,unit=x,e=y)
    print("Longitudinal control")
    _,L=report(grid(40),step=.04,unit=axis,e=axis)
    print("Independent shell settings, Cartesian probe")
    B=run(.3,6,scale=.06,unit=x,e=y)
    C=run(.0003,6,scale=.24,unit=x,e=y)
    print("Absolute longitudinal residual",abs(L),"grid-shell discrepancy",np.abs(np.subtract(A,B)))
    assert abs(L)<2.e-6 and max(abs(np.subtract(A,B)))<1.e-5

from fractions import Fraction as F
from collections import Counter
from math import isqrt
from pathlib import Path
import argparse
import verify_flip_limit as legacy

SCALE=10**11
P0=F(84,25)
CA=F(711,1000)
CB=F(712,1000)
def root_pair(v):
    n=isqrt(int(v*SCALE*SCALE))
    return F(n,SCALE),F(n+1,SCALE)
def cell(lo,hi,near):
    B=min(F(637,1000)**2,F(1,2)-lo)
    rho=min(F(637,1000),root_pair(B)[1])
    g0=(1+root_pair(1-4*hi)[0])/2
    u=g0*g0
    hs=(1+B/u)/u
    H=root_pair(hs)[1]
    js=min(hs,max(1,(1+B/u)*(1-B+B**2/u)**2)/u)
    if near:
        c,chi=CA,CB
    else:
        for i in range(1000,710,-1):
            c=F(i,1000)
            if 1-c*(1+B)+c*lo*(2*c-1-c*c*hi)>=0:break
        chi=c
    w=CB-lo/5
    if not near and c<w:return None
    rl=1-chi*hi
    if rl<=rho:return None
    dtop=hi*H/(rl-rho)
    for first in range(4,20):
        k=first-1
        d=max(dtop+(rho/rl)**k*max(F(0),rho-dtop),hi*js)
        e=(P0-1)*c if near else (P0-1)*(c+c*c*lo/2)+(first-P0)*(c-w)/(1-w*lo)
        gain=e+e**2*lo/2
        if e>0 and d<=1+lo*gain and gain*(1+lo*gain-d)>=js:return (first,c,rho,g0,H)
def windows():
    for a,b,n,near in [(F(0),F(1,100),32,True),(F(1,100),F(23,100),600,False)]:
        points=[a+(b-a)*i/n for i in range(n+1)]
        bounds=[legacy.tail_cutoff(l,h) for l,h in zip(points,points[1:])]
        start=0
        while start<n:
            # Accept longer intervals only with a first length at most every original cutoff.
            end=start+1
            while end<=n:
                r=cell(points[start],points[end],near)
                if r is None or r[0]>min(bounds[start:end]):break
                end+=1
            end-=1
            assert end>start
            l,h=points[start],points[end]; yield (l,h,near,*cell(l,h,near))
            start=end
def lean_table(cells):
    header = ["import LongBoxRow", "", "/-! Generated rational long-segment witnesses. -/",
              "namespace ChenLin.LongBoxTable", "", "def rows : List Row := ["]
    lines = []
    for lo, hi, near, first, c, rho, g0, H in cells:
        values = (lo, hi, str(near).lower(), first, c, rho, g0, H)
        lines.append("  ⟨" + ", ".join(map(str, values)) + "⟩")
    return "\n".join(header + [",\n".join(lines), "]", "", "end ChenLin.LongBoxTable", ""])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description="Rebuild the 39 verified long-segment rows.")
    parser.add_argument("--write", type=Path, metavar="LEAN_PATH",
                        help="Write the exact rational witnesses to this Lean source.")
    options = parser.parse_args()
    cells = list(windows())
    if options.write:
        options.write.write_bytes(lean_table(cells).encode("utf-8"))
    else:
        print(len(cells), Counter(z[3] for z in cells))
        for z in cells:
            print(*z)


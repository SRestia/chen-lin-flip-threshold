"""Spectral moment and Taylor certificates for the finitely many paired spiders."""

from fractions import Fraction as F
from functools import cache
from spider_pairing_cases import constants, sqrt_hi, intervals
from fourth_moment_intervals import I,S,cn


def box(a,b=None):
    if b is None: b=a
    return I((a*S).__floor__(),(b*S).__ceil__())


def horner(coeff,y,parity):
    result=cn(0)
    for i in reversed(range(parity,len(coeff),2)):
        result=coeff[i]-y*result
    return result


@cache
def setup(lo,hi,top):
    r,_,_=constants(hi)
    c=(r-F(1,2))/(r*r)
    lb=F(1)
    ub=F(1)
    bounds=[cn(1)]
    for _ in range(top):
        lb /= 1-c*lo
        ub /= r
        bounds.append(box(lb,ub))
    coeffs=[[bounds[min(t+1,k-1)] for t in range(k)] for k in range(top+1)]
    return r,c,coeffs


def verifies(legs,lo,hi,yslices=18):
    top=max(legs)-1
    r,c,coeffs=setup(lo,hi,top)
    qs=box(lo,hi)
    H=[cn(0) for t in range(top)]
    for i,j in intervals(legs):
        for t in range(j):
            if t<i:
                # Both factors count the same number of steps except at the initial ratio.
                H[t]=H[t]+(coeffs[j][t]-coeffs[i][t])
            else:
                H[t]=H[t]+coeffs[j][t]
    odd=len(legs)%2
    unpaired=coeffs[legs[0]-1] if odd else []
    largest=0
    data=[]
    m0=cn(0)
    e0=cn(0)
    for k in range(yslices):
        y=box((F(1,2)-lo)*k/yslices,(F(1,2)-lo)*(k+1)/yslices)
        he=horner(H,y,0)
        ho=horner(H,y,1)
        u=horner(unpaired,y,0)
        v=horner(unpaired,y,1)
        norm=he.sq()+y*ho.sq()
        largest=max(norm.h,largest)
        m0=I(min(m0.l,he.l),max(m0.h,he.h))
        e0=I(min(e0.l,u.l),max(e0.h,u.h))
        data.append((y,he,ho,u,v,norm))
    t=sqrt_hi(hi*F(largest,S))
    if t>=3:
        return False
    rem=box(1/(2*(1-t/3)))
    for y,he,ho,u,v,norm in data:
        bound=-he
        if odd:
            bound=bound-u-y*ho+y*(u*he+y*v*ho)+qs*(e0*m0)
        bound=bound+(1+odd)*rem*(y*norm+qs*m0.sq())
        if bound.h>box(c*sum(max(k-2,0) for k in legs)).l:
            return False
    return True


def reduce_all(return_blocks=False):
    from spider_pairing_cases import small_bad, sets, middle, large, envelope, survives_integrated
    tests=[s for s in sets(61,10) if small_bad(s)]
    residual=set()
    blocks=[]
    for i in range(16):
        lo,hi=F(i,64),F(i+1,64)
        pool=tests if i<4 else middle(lo,hi)
        weights=envelope(lo,100)
        fail={s for s in pool if not verifies(s,lo,hi) and survives_integrated(s,weights)}
        print(lo,hi,len(pool),"->",len(fail),sorted(fail),flush=True)
        residual.update(fail)
        blocks.append((lo,hi,fail))
    high=large()
    residual.update(high)
    blocks.append((F(1,4),F(1,2),high))
    print("q>=1/4",len(high),sorted(high))
    print("union",len(residual),sorted(residual))
    return (residual,blocks) if return_blocks else residual


if __name__=="__main__":
    reduce_all()

"""Exact rational outer list for the paired spiders, including the short tails."""

from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from pathlib import Path
from spider_pairing_core import core, envelope, quarter


def sqrt_lo(a):
    scale = 10**7
    return F(isqrt((a.numerator*scale*scale)//a.denominator), scale)


def sqrt_hi(a):
    return sqrt_lo(a) + F(1, 10**7)


def constants(q):
    r = (1 + sqrt_lo(1-4*q))/2
    v = sqrt_hi((2*r*r-r+F(1,2))/r**4)
    theta = sqrt_hi(1-1/r+1/(2*r*r)) + (1-r)*v
    return r, v, theta


def sets(total, count, start=1, chosen=()):
    if len(chosen)>=2:
        yield chosen
    if len(chosen)<count:
        for k in range(start,total+1):
            yield from sets(total-k, count, k+1, chosen+(k,))


def intervals(legs):
    offset = len(legs)%2
    return [(legs[i]-1, legs[i+1]-1) for i in range(offset,len(legs),2)]


def small_bad(legs):
    ends = intervals(legs)
    power = F(81,100)
    D = sum(min(F(7,5), (power**i-power**j)/(1-power)) for i,j in ends)
    mean_cost = F(13,5) if len(legs)%2 else F(1)
    return mean_cost*D+D*D/2 > F(49,100)*sum(max(0,k-2) for k in legs)


def middle(qlo,qhi):
    r,v,t = constants(qhi)
    width = v*sqrt_hi(qhi)
    majorant = envelope(qlo, 140)
    raw = [x/2 for x in majorant]
    cost = 1+width/2
    _,n,m = core([x*cost for x in raw])
    results = set()
    @cache
    def fine(i,j):
        diam = width
        if t<1:
            diam = min(diam, sqrt_hi(qhi)*(t**i-t**j)/(1-t))
        return (1+diam/2)**2
    for legs in sets(n,m):
        if prod(raw[k-1] for k in legs)*prod(fine(i,j) for i,j in intervals(legs))>1:
            results.add(legs)
    return results


def survives_integrated(legs,weights):
    means = [w/2 for w in weights]
    def c_bound(a,b):
        if a==0 or b==0:
            return means[a+b]
        return min(2*means[a-1]*means[b],2*means[a]*means[b-1])
    bounds = [weights[k-1] for k in legs]
    original = prod(bounds)
    if original<=1:
        return False
    # Short member inward, long member outward. Optional shortest one outward.
    offset = len(legs)%2
    outward = [i for i in range(len(legs)) if i<offset or (i-offset)%2==1]
    for i in outward:
        if original*means[legs[i]]<=bounds[i]:
            return False
        for j in range(len(legs)):
            if j==i:
                continue
            if j in outward:
                bound=c_bound(legs[i],legs[j])
            else:
                bound=c_bound(legs[i]+1,legs[j]-1)
            if original*bound<=bounds[i]*bounds[j]:
                return False
    return True


def large():
    weights = quarter(100)
    _,n,m = core(weights)
    return {legs for legs in sets(n,m) if survives_integrated(legs,weights)}


if __name__=="__main__":
    groups = {"small":{s for s in sets(61,10) if small_bad(s)}}
    grid = [F(i,64) for i in range(4,17)]
    for lo,hi in zip(grid,grid[1:]):
        groups[f"{lo}..{hi}"] = middle(lo,hi)
    groups["large"] = large()
    combined = set.union(*groups.values())
    for key,group in [*groups.items(),("union",combined)]:
        print(key,len(group), max((sum(s) for s in group),default=0),max(map(len,group),default=0),flush=True)
    target=Path(__file__).with_name("spider-pairing-before-spectral.txt")
    with target.open("w",encoding="utf8") as out:
        for s in sorted(combined,key=lambda k:(len(k),sum(k),k)):
            print(",".join(map(str,s)),file=out)

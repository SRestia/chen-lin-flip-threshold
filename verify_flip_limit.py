"""Candidate exact asymptotic threshold, with separate long- and short-run checks."""

from fractions import Fraction as F
from fourth_moment_intervals import I, S
from spider_spectral_cases import box
from verify_four_flip_blocks import certify_cell, sqrt_bounds


PLOW = F(84, 25)
CUT = F(23, 100)
CA = F(711, 1000)
CB = F(712, 1000)
HIGH_RATE = F(87, 100)


def power_bounds(base, power):
    val = base**power.numerator
    k = power.denominator
    low, high = 0, 4*S
    while high**k * val.denominator < S**k * val.numerator:
        high *= 2
    lhs = S**k * val.numerator
    while high-low>1:
        mid = (low+high)//2
        if mid**k * val.denominator <= lhs:
            low=mid
        else:
            high=mid
    return I(low, high)


def interval_rate(lo, hi):
    rho=min(F(637,1000),sqrt_bounds(F(1,2)-lo)[1])
    bb=rho**2
    left,right=711,1001
    while right-left>1:
        mid=(left+right)//2
        c=F(mid,1000)
        if 1-c-c*bb+c*lo*(2*c-1-c*c*hi)>=0:
            left=mid
        else:
            right=mid
    return F(left,1000),rho


def tail_cutoff(lo,hi):
    c,rho=interval_rate(lo,hi)
    h0=(1+sqrt_bounds(1-4*hi)[0])/2
    h2=(1+(rho/h0)**2)/h0**2
    h=sqrt_bounds(h2)[1]
    long_h2=F(0)
    for i in range(32):
        a,b=rho**2*i/32,rho**2*(i+1)/32
        bracket=1-a+b**2/h0**2
        long_h2=max(long_h2,(1+b/h0**2)*bracket**2/h0**2)
    long_h2=min(h2,long_h2)
    near=hi<=F(1,100)
    if near:
        c_lo, c_hi = CA, CB
    else:
        c_lo = c_hi = c
        assert c >= CB-lo/5
    b0=1-c_hi*hi
    w=CB-lo/5
    for k in range(4,26):
        z=(rho/b0)**(k-1)
        dinf=hi*h/(b0-rho)
        # Use an upper bound of the interpolation on 0 <= z' <= z.
        d=max(dinf,dinf+z*max(0,rho-dinf), hi*long_h2)
        if near:
            # lambda <= R_bare^(-(PLOW-1)) for every t>=k.
            e=(PLOW-1)*CA
        else:
            # log L >= q*e for L = R_final^(k-PLOW)/R_base^(k-1).
            u=w+w*w*hi/(2*(1-w*hi))
            e=(k-1)*(c_lo+c_lo*c_lo*lo/2)-(k-PLOW)*u
        if e<=0:
            continue
        gain=e+e*e*lo/2
        if 1+lo*gain>d and gain*(1+lo*gain-d)>=long_h2:
            return k
    raise AssertionError(("tail",float(lo),float(hi)))


def local_rates(lo,hi,high,top,endpoint=False):
    result={}
    for t in range(1,top+1):
        exponent=2*t-PLOW-1 if endpoint else 2*(t-PLOW)
        if high:
            u=power_bounds(HIGH_RATE,exponent)
            at=hi if exponent<0 else lo
            result[t]=(u,box((F(u.l,S)-1)/at))
            continue
        # Bound R_final between two linear functions of q on this interval.
        c=(CB-lo/5) if exponent>0 else (CA-hi/5)
        base=1-c*(hi if exponent>0 else lo)
        u=power_bounds(base,exponent)
        at=hi if 0<exponent<1 else lo
        if at==0:
            divided=box(-exponent*c)
        else:
            other=power_bounds(1-c*at,exponent)
            divided=box((F(other.l,S)-1)/at)
        result[t]=(u,divided)
    return result


def short_analytic():
    # pi lies in (3.14159,3.14160), so a=4/pi^2 is in [.40528,.40529].
    s=box(F(40528,100000),F(40529,100000))
    # t=1: (1-cq+q^2/5)^(-2(P-1)) >= 1+2q/(1-a).
    # t=2: lower bound 1+Aq+Bq^2, with A=4a/(1-a^2).
    for t in (1,2):
        emin=2*(2/(1-F(40528,100000))-t)
        emax=2*(2/(1-F(40529,100000))-t)
        sec=emin*(emin+1)*(CA-CUT/5)**2/2-emax/5
        assert sec>0
        if t==1:
            continue
        amin=4*F(40528,100000)/(1-F(40528,100000)**2)
        amax=4*F(40529,100000)/(1-F(40529,100000)**2)
        a=box(amin,amax)
        b=box(sec)-1
        x=a+1-s
        u=1-s.sq()
        v=a-1-3*s
        assert (x*v+b*u+2*s*(1-s)).l>0
        assert (x*b+b*v-s).l>0
        assert b.l>0


def verify():
    short_analytic()
    tail_rate=F(798,1000)
    beta=F(1,2)-CUT
    assert tail_rate**3-tail_rate**2+(CUT+beta)*tail_rate-beta>=0
    assert (2*tail_rate**6)**25 <= HIGH_RATE**116
    stages=((F(0),F(1,100),32,False),
            (F(1,100),CUT,600,False),
            (CUT,F(1,3),100,True))
    for lo,hi,n,high in stages:
        checked=0
        hist={}
        for i in range(n):
            l,h=lo+(hi-lo)*i/n,lo+(hi-lo)*(i+1)/n
            cutoff=8 if high else tail_cutoff(l,h)
            hist[cutoff]=hist.get(cutoff,0)+1
            rates=local_rates(l,h,high,cutoff-1)
            q=box(l,h)
            pending=[(box(F(0),F(1)),None)]
            while pending:
                z,u=pending.pop()
                checked+=1
                t=certify_cell(q,z,rates,high,u,first=1 if high else 3,top=cutoff-1,endpoints=False)
                if not t: continue
                if z.h-z.l>S//32:
                    mid=(z.l+z.h)//2
                    pending.extend((w,u) for w in (I(z.l,mid),I(mid,z.h)))
                elif u is None:
                    pending.append((z,box(F(0),F(1))))
                elif u.h-u.l>S//32:
                    mid=(u.l+u.h)//2
                    pending.extend((z,v) for v in (I(u.l,mid),I(mid,u.h)))
                else:
                    raise AssertionError(("short",t,float(l),float(h),z,u))
        print("Verified",checked,"boxes for",lo,"to",hi,"cutoffs",hist,flush=True)


if __name__ == "__main__":
    verify()

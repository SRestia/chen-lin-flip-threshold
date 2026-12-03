"""Endpoint savings for the exact flip threshold."""

from fractions import Fraction as F
from fourth_moment_intervals import I, S, cn
from spider_spectral_cases import box
from verify_four_flip_blocks import mean_coefficient
from verify_flip_limit import CA, CB, CUT, HIGH_RATE, PLOW, interval_rate, local_rates, power_bounds, sqrt_bounds, tail_cutoff


def endpoint_cutoff(lo, hi):
    c,rho=interval_rate(lo,hi)
    g=(1+sqrt_bounds(1-4*hi)[0])/2
    h2=(1+(rho/g)**2)/g**2
    tight=F(0)
    for i in range(32):
        a,b=rho**2*i/32,rho**2*(i+1)/32
        tight=max(tight,(1+b/g**2)*(1-a+b**2/g**2)**2/g**2)
    h2=min(h2,tight)
    k=tail_cutoff(lo,hi)
    for t in range(4,k):
        if hi<=F(1,100):
            e=(PLOW-1)*CA
        else:
            w=CB-lo/5
            u=w+w*w*hi/(2*(1-w*hi))
            e=(2*t-2)*(c+c*c*lo/2)-(2*t-1-PLOW)*u
        if e>0 and e+e*e*lo/2>=h2:
            return t
    return k


def covers(q, lam, rates, top, second=None):
    beta = box(F(1,2))-q
    r2=box(F(637,1000)**2)
    beta=I(min(beta.l,r2.l),min(beta.h,r2.h))
    mu=beta*lam
    m=[cn(1),mu]
    ratio=I(mu.l,beta.h)
    if second is not None:
        ratio=mu+(beta-mu)*second
        m.append(mu*ratio)
        ratio=I(ratio.l,beta.h)
    while len(m)<=top:
        m.append(m[-1]*ratio)
    for t in range(1,top+1):
        loss,_=mean_coefficient([1]*t+[-1]*t,q,m)
        if (rates[t][1]+loss).l<0:
            return False
    return True


def verify():
    assert 2*F(798,1000)**7 <= F(power_bounds(HIGH_RATE,9-PLOW).l,S)
    for lo,hi,n,high in ((F(0),F(1,100),32,False),(F(1,100),CUT,600,False),(CUT,F(1,3),100,True)):
        checked=0
        for i in range(n):
            l,h=lo+(hi-lo)*i/n,lo+(hi-lo)*(i+1)/n
            top=4 if high else endpoint_cutoff(l,h)-1
            rates=local_rates(l,h,high,top,endpoint=True)
            q=box(l,h)
            pending=[(box(F(0),F(1)),None)]
            while pending:
                z,u=pending.pop()
                checked+=1
                if covers(q,z,rates,top,u):
                    continue
                if z.h-z.l>S//32:
                    mid=(z.l+z.h)//2
                    pending.extend((v,u) for v in (I(z.l,mid),I(mid,z.h)))
                elif u is None:
                    pending.append((z,box(F(0),F(1))))
                elif u.h-u.l>S//32:
                    mid=(u.l+u.h)//2
                    pending.extend((z,v) for v in (I(u.l,mid),I(mid,u.h)))
                else:
                    raise AssertionError((l,h,z,u))
        print("Endpoint checks:",lo,hi,checked,flush=True)


if __name__ == "__main__":
    verify()

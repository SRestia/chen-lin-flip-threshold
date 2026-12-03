#!/usr/bin/env python3
"""Arithmetic certificate for the Chen--Lin path direction-flip threshold.

Run with Python 3.10 or later:
    python chen_lin_flip_threshold_certificate.py

No third-party imports, input files, random choices or network access.
The accompanying proof gives the reduction of all tournament kernels and all
path lengths to the closed intervals checked here. Bounds on transcendental
constants use rational Taylor enclosures. Negative results raise exceptions.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O so every certificate assertion is checked.")

S = 1 << 36


@dataclass(frozen=True)
class I:
    """Closed interval [l/S,h/S]. All arithmetic rounds outwards."""
    l: int
    h: int

    def __add__(self, other):
        if isinstance(other, int):
            other = cn(other)
        return I(self.l + other.l, self.h + other.h)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.h, -self.l)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return cn(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, int):
            other = cn(other)
        values = [x*y for x in (self.l, self.h) for y in (other.l, other.h)]
        return I(min(values)//S, -((-max(values))//S))

    __rmul__ = __mul__

    def sq(self):
        enclosure = self*self
        return I(max(0, enclosure.l), enclosure.h)


def cn(n):
    return I(S*n, S*n)


def box(a, b=None):
    b = a if b is None else b
    return I((a*S).__floor__(), (b*S).__ceil__())


def verify_pi_constants():
    def atan_enclosure(x):
        lower = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(16))
        return lower, lower + x**33 / 33
    l5, u5 = atan_enclosure(F(1, 5))
    l239, u239 = atan_enclosure(F(1, 239))
    # Machin's identity pi = 16 atan(1/5) - 4 atan(1/239).
    lo, hi = 16*l5 - 4*u239, 16*u5 - 4*l239
    small, large = 4/hi**2, 4/lo**2
    assert F(40528,100000) < small < large < F(40529,100000)
    assert F(711,1000) < 1/(1+large) < 1/(1+small) < F(712,1000)
    assert 2/lo < F(637,1000)
    assert F(84,25) < 2/(1-small)
    print("Checked rational bounds for pi, the spectral radius and the target exponent.", flush=True)



# Cubic resolvent and its first-two-moment comparison.
BASE = box(F(7937, 10000))
TOP = 44
LIMIT = 19


def get(seq, n):
    return seq[n] if n >= 0 else cn(0)


def mid(interval):
    z = (interval.l + interval.h) // 2
    return I(z, z)


def model(q, mu, limit=LIMIT, exact_center=False):
    """Single-atom model and its ratio by (1+mu*z^2)^2."""
    qc, mc = mid(q), mid(mu)
    # Factor the denominator at the center of the input intervals.
    reference = [cn(1)]
    if exact_center:
        numerators = [1]
        denominator = 1
        for n in range(1, limit):
            val = S * numerators[n - 1]
            if n >= 2:
                val -= S * (qc.l + mc.l) * numerators[n - 2]
            if n >= 3:
                val += S**2 * mc.l * numerators[n - 3]
            numerators.append(val)
            reference.append(I(val // denominator, -((-val) // denominator)))
            denominator *= S
    else:
        for n in range(1, limit):
            reference.append(get(reference, n - 1) - (qc + mc) * get(reference, n - 2)
                             + mc * get(reference, n - 3))
    shift, values, quotients = [], [], []
    for n in range(limit):
        shift.append((q - qc) * get(reference, n - 2)
                     + (mu - mc) * (get(reference, n - 2) - get(reference, n - 3)))
        val = reference[n] + mu * get(reference, n - 2)
        val -= sum(shift[j] * values[n-j] for j in range(2, n+1))
        values.append(val)
        quotients.append(val - 2 * mu * get(quotients, n - 2)
                         - mu.sq() * get(quotients, n - 4))
    return values, quotients


def certificates(q, lam):
    variable = 1 - box(F(5, 7)) * q
    rate = I(min(BASE.l, variable.l), min(BASE.h, variable.h))
    powers = [cn(1)]
    for _ in range(TOP + 1):
        powers.append(powers[-1] * rate)
    beta = box(F(1, 2)) - q
    mu = beta * lam
    model_means, b = model(q, mu, TOP, exact_center=True)
    # J_h = E[(y-mu)^2 y^h], with y in [0,beta].
    var = mu * (beta - mu)
    moments = [I(0, max(0, var.h))]
    for _ in range(TOP // 2):
        moments.append(moments[-1] * beta)
    # D_mu-D_nu = q z^6 B(z) D_nu(z) sum (-z^2)^h J_h.
    shift = []
    for k in range(TOP - 6):
        shift.append(q * sum((-1)**h * b[k-2*h] * moments[h]
                             for h in range(k // 2 + 1)))
    actual = []
    can_compare = True
    for j in range(TOP):
        val = model_means[j] - sum(shift[k] * actual[j-6-k] for k in range(j-5))
        k = j - 6
        if k >= 0:
            can_compare = can_compare and b[k].l >= 0
            if k >= 2:
                can_compare = can_compare and actual[k].l >= (beta * actual[k-2]).h
        hi = min(S, val.h, model_means[j].h if can_compare else S)
        if val.l > hi or hi < 0:
            return -1
        actual.append(I(max(0, val.l), hi))
        if j >= 1:
            if hi > powers[j-1].l:
                return 0
            if 2 * hi <= powers[j+1].l:
                return j+1
    return 0


def verify_high():
    pending = [(box(F(1, 4), F(1, 3)), box(F(0), F(1)))]
    hist = {}
    visited = 0
    while pending:
        q, lam = pending.pop()
        visited += 1
        n = certificates(q, lam)
        if n:
            hist[n] = hist.get(n, 0) + 1
            continue
        by_q = (q.h - q.l) * 12 > lam.h - lam.l
        old = q if by_q else lam
        mid = (old.l + old.h) // 2
        assert old.l < mid < old.h, (q, lam)
        for part in (I(old.l, mid), I(mid, old.h)):
            pending.append((part, lam) if by_q else (q, part))
    assert 2 * F(7937, 10000)**3 < 1
    print("Checked", visited, "nodes;", sum(hist.values()), "boxes.")
    print("Block lengths:", sorted(hist.items()))


# Exact spectral and Gram bounds for the finitely many short segments.


def sqrt_bounds(x):
    scale = 10**8
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    return F(lower, scale), F(lower + 1, scale)


def mean_coefficient(word, q, m):
    # Mean = 1-q*loss, centered part = p(B)d.
    loss = cn(0)
    p = []
    for sign in word:
        a = 1-q*loss
        loss += sign*sum((-1)**k*p[2*k]*m[k] for k in range((len(p)+1)//2))
        p = [sign*a] + [sign*v for v in p]
    return loss, p


def energy(p, m):
    return sum((1 if (j-k)%4 == 0 else -1)*(1 if j == k else 2)*p[j]*p[k]*m[(j+k)//2]
               for j in range(len(p)) for k in range(j%2, j+1, 2))


def sqrt_hi_scaled(x):
    return I(0, isqrt(max(0,x.h)*S)+1)


def certify_cell(q, lam, rates, high, split_m2=None, first=1, top=None, endpoints=True):
    top = top or (6 if high else 8)
    cap = min(fraction_hi(q), F(637, 1000)**2)
    rho = box(sqrt_bounds(cap)[1])
    bh = box(cap)
    beta = box(F(1,2))-q
    beta = I(min(beta.l,box(F(637,1000)**2).l), min(beta.h,box(F(637,1000)**2).h))
    mu = beta*lam
    m = [cn(1),mu]
    ratio = I(mu.l,beta.h)
    if split_m2 is not None:
        ratio = mu + (beta-mu)*split_m2
        m.append(mu*ratio)
        ratio = I(ratio.l,beta.h)
    while len(m)<2*top+2:
        m.append(m[-1]*ratio)
    a = [cn(1)]
    for t in range(1,top+1):
        loss,p = mean_coefficient([1]*t,q,m)
        val = 1-q*loss
        a.append(I(max(0,val.l),min(S,val.h)))
        if t < first:
            continue
        loss_g,pg = mean_coefficient([1]*t+[-1]*t,q,m)
        if endpoints and t <= (3 if high else 4):
            if (rates[-t][1]+loss_g).l < 0:
                return -t
        v = energy(p,m)
        cross = energy(pg,m)
        # Positive-coefficient triangle inequality for the finite-rank correction to B^t.
        rhos = [cn(1)]
        for _ in range(2*t):
            rhos.append(rhos[-1]*rho)
        corr = sum((j+1)*a[t-2-j]*rhos[j] for j in range(t-1))
        dupper = (rhos[t]+q*corr).sq()
        u, divided = rates[t]
        gram=dupper+q*v
        if gram.h <= u.l and (divided+loss_g).l >= 0 and ((divided+loss_g)*(u-gram)).l >= cross.h:
            continue
        # Also use its Hilbert--Schmidt norm with the exact mixed trace.
        trace = sum((j+1)*(-1)**(t+(t+j)//2)*a[t-2-j]*m[(t+j)//2]
                    for j in range(t%2,t-1,2))
        # Frobenius norm of B^t minus the rank correction.
        c2 = correction_squared(t,a,m)
        hs = (1-2*q)*rhos[2*t-2]-2*q*trace+q.sq()*c2
        # An operator-norm variant keeps rho^t at q=0.
        dupper = I(0, min(dupper.h,hs.h,(rhos[t]+q*sqrt_hi_scaled(c2)).sq().h))
        gram = dupper+q*v
        if gram.h > u.l or ( (divided+loss_g)*(u-gram) ).l < cross.h or (divided+loss_g).l < 0:
            return t
    return 0


def correction_squared(t,a,m):
    terms=[(i,j,a[t-2-i-j]) for i in range(t-1) for j in range(t-1-i)]
    result=cn(0)
    for index,(i,j,c) in enumerate(terms):
        for k,l,d in terms[:index+1]:
            if (i-k)%2 or (j-l)%2:
                continue
            sign = (-1)**(((i-k)+(j-l))//2)
            multiplicity = 1 if (i,j)==(k,l) else 2
            result += int(sign)*multiplicity*c*d*m[(i+k)//2]*m[(j+l)//2]
    return result


def fraction_hi(q):
    return F(1,2)-F(q.l,S)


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


def verify_main():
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


# Endpoint improvement of the finite-length bound.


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


def verify_endpoints():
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


# Independent exact check of the two-mode perturbation calculation.


def coefficient(signs,omega):
    # Track [epsilon^2] of the constant part and [epsilon] of both modes.
    # The normalized constant input has [epsilon^0] equal to one throughout.
    c=x=y=F(0)
    for s in signs:
        c,x,y=c-s*x,s*(1-omega*y),s*omega*x
    return c


def interval_sum(signs,omega):
    tau=[1]
    for s in signs:tau.append(tau[-1]*s)
    return sum((-1)**k*omega**(2*k-2)*sum(tau[i]*tau[i+2*k] for i in range(len(tau)-2*k))
               for k in range(1,len(signs)//2+1))


def verify_upper_words():
    count = 0
    for n in range(1, 13):
        for signs in product((-1, 1), repeat=n):
            for omega in (F(1, 3), F(3, 5)):
                assert coefficient(signs, omega) == interval_sum(signs, omega)
            count += 1
    assert count == 8190
    print("Verified two perturbations on all 8190 orientation words through length 12.", flush=True)


if __name__ == "__main__":
    verify_pi_constants()
    verify_high()
    verify_main()
    verify_endpoints()
    verify_upper_words()
    print("All certificate assertions passed.", flush=True)

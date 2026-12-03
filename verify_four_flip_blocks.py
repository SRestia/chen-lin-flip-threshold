"""Finite singular-norm checks for the four-edge-per-flip estimate."""

from fractions import Fraction as F
from math import isqrt
from fourth_moment_intervals import I, S, cn
from spider_spectral_cases import box
from verify_few_flips import sqrt_bounds


def fifth_root(x):
    """Outward dyadic interval for a positive fifth root."""
    low, high = 0, 4*S
    while high**5 * x.denominator < S**5 * x.numerator:
        high *= 2
    while high-low > 1:
        mid = (low+high)//2
        if mid**5 * x.denominator <= S**5 * x.numerator:
            low = mid
        else:
            high = mid
    return I(low, high)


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


def cell_rates(lo,hi,high):
    if high:
        rt={t:(box(F(22,25)**(2*(t-4))),
                   box((F(22,25)**(2*(t-4))-1)/(hi if t<4 else lo)))
                for t in range(1,7)}
        for t in range(1,4):
            a=F(22,25)**(2*t-5)
            rt[-t]=(box(a),box((a-1)/(hi if a>=1 else lo)))
        return rt
    beta=min(F(637,1000),sqrt_bounds(F(1,2)-lo)[1])**2
    c=F(711,1000)
    for num in range(712,1001):
        candidate=F(num,1000)
        if 1-candidate-candidate*beta+candidate*lo*(2*candidate-1-candidate**2*hi)<0:
            break
        c=candidate
    rt={}
    for t in list(range(1,9))+list(range(-1,-5,-1)):
        power=8*(t-4) if t>0 else 4*(-2*t-5)
        min_base=1-c*(hi if power>0 else lo)
        u=fifth_root(min_base**power)
        secant_at = hi if 0 < power < 5 else lo
        if secant_at == 0:
            divided=box(-F(power,5)*c)
        else:
            l=fifth_root((1-c*secant_at)**power)
            divided=box((F(l.l,S)-1)/secant_at)
        rt[t]=(u,divided)
    return rt


def verify():
    cut=F(47,200)
    for lo,hi,grid,high in ((F(0),cut,1000,False),(cut,F(1,3),100,True)):
        checked=0
        for i in range(grid):
            l,h=lo+(hi-lo)*i/grid,lo+(hi-lo)*(i+1)/grid
            rates=cell_rates(l,h,high)
            q=box(l,h)
            lam=box(F(0),F(1))
            pending=[(lam,None)]
            while pending:
                z,u=pending.pop()
                checked+=1
                t=certify_cell(q,z,rates,high,u)
                if not t: continue
                if z.h-z.l>S//16:
                    mid=(z.l+z.h)//2
                    pending.extend((v,u) for v in (I(z.l,mid),I(mid,z.h)))
                elif u is None:
                    pending.append((z,box(F(0),F(1))))
                elif u.h-u.l>S//16:
                    mid=(u.l+u.h)//2
                    pending.extend((z,v) for v in (I(u.l,mid),I(mid,u.h)))
                else:
                    raise AssertionError((t,float(l),float(h),z,u))
        print("Verified",checked,"boxes for",lo,"to",hi,flush=True)


if __name__ == "__main__":
    verify()

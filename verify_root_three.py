"""Enclose eighth moments of averages of two complementary rooted path profiles."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from fourth_moment_intervals import I,S,cn
from spider_spectral_cases import box
from spider_pairing_cases import envelope,quarter,constants,sqrt_hi
from functools import cache


def root_up(x):
    return I(0,isqrt(max(0,x.h)*S)+1)


def power(x,k):
    a=cn(1)
    for _ in range(k):
        a=a*x
    return a


def data(q,lam,top):
    bound=box(F(1,2))-q
    cap=box(F(41,100))
    beta=I(min(bound.l,cap.l),min(bound.h,cap.h))
    m=[cn(1),lam*beta]
    while len(m)<=top:
        m.append(m[-1]*I(m[1].l,beta.h))
    a=[cn(1)]; l=[cn(0)]
    for j in range(top):
        l.append(l[-1]+sum((-1)**h*a[j-1-2*h]*m[h] for h in range((j+1)//2)))
        b=1-q*l[-1]
        al=I(max(0,b.l),min(a[-1].h if q.h<=S//4 else S,b.h))
        if al.l>al.h:
            return None
        a.append(al)
    return a,l,m


def difference(a,i,j):
    return [a[j-1-k]-(a[i-1-k] if k<i else 0) for k in range(j)]


def variance(poly,m):
    return sum((1 if (i-j)%4==0 else -1)*(1 if i==j else 2)*poly[i]*poly[j]*m[(i+j)//2]
               for i in range(len(poly)) for j in range(i%2,i+1,2)) if poly else cn(0)


def quantities(q, stats, i,j):
    a,l,m=stats
    half=box(F(1,2))
    M=a[i-1]+(a[j]-a[i])*half
    loss=l[i-1]+(l[j]-l[i])*half
    var=variance(difference(a,i,j),m)*box(F(1,4))
    tailvar=variance(difference(a,i-1,j-1),m)
    upper=min(a[i-1].h+a[j-1].h,max(a[i-1].h,a[j-1].h)+root_up(q*tailvar).h//2+1)
    U=I(0,upper)
    p8=sum(power(M,k) for k in range(8))
    rem=sum((7-k)*power(M,6-k)*power(U,k) for k in range(7))
    deficit=loss*p8-rem*var
    cap=min(power(U,2).h,(4*a[i-1]*a[j-1]).h)
    return deficit,I(0,cap)


def pair_cover(q,stats,i,j):
    deficit,cap=quantities(q,stats,i,j)
    return deficit.l>=0 or cap.h<=S


@cache
def majorants(lo,hi):
    if lo>=F(1,4):
        h=[x/2 for x in quarter(45)]
        return [box(max(h[k:k+7])) for k in range(32)]
    if hi<=F(1,4):
        return [box(x/2) for x in envelope(lo,32)]
    raise ValueError("split q=1/4")


def weighted_single(q,stats,c):
    a,l,m=stats
    third=box(F(1,3))
    M=(1+2*a[c])*third
    pol=difference(a,0,c); pol=[2*x for x in pol];pol[0]=pol[0]-1
    var=variance(pol,m)*box(F(1,9))
    vt=variance(difference(a,0,c-1),m)
    U=(1+2*a[c-1]+root_up((2*a[c-1]-1).sq()+4*q*vt))*third
    rem=sum((5-k)*power(M,4-k)*power(U,k) for k in range(5))
    return 2*third*l[c]*sum(power(M,k) for k in range(6))-rem*var


def trip_cover(q,stats,i,j,c,lower_only,lo,hi,weighted=False):
    a,l,m=stats
    pairloss,cap=quantities(q,stats,i,j)
    pair4=1-q*pairloss
    upper=majorants(lo,hi)
    a0,a1=upper[c-1:c+1]
    if not lower_only:
        a0=I(0,min(a0.h,a[c-1].h));a1=I(0,min(a1.h,a[c].h))
    mult=2 if weighted else 1
    if (cap.sq()*mult*2*a0*a1).h<=S or (pair4*mult*mult*8*power(a0,3)*a1).h<=S:
        return True
    if c>=4 and (pairloss.l>=0 or cap.h<=S):
        return True
    if lower_only:
        return False
    var=variance(difference(a,0,c),m)
    if weighted:
        # E[(1-d)v_c] = -q * E[Re p_c], and (1-d)<=2.
        real=sum((-1)**h*a[c-1-2*h]*m[h] for h in range((c+1)//2))
        second=a[c].sq()+q*(2*var-2*a[c]*real)
        if (cap.sq()*second).h<=S:
            return True
        D=weighted_single(q,stats,c)
        return (D+pairloss-q*D*pairloss).l>=0
    if (cap.sq()*(a[c].sq()+q*var)).h<=S:
        return True
    upper4=2*a0
    D=l[c]*sum(power(a[c],k) for k in range(4))-var*sum(
        (3-k)*power(a[c],2-k)*power(upper4,k) for k in range(3))
    if c>=4:
        D=I(max(0,D.l), max(0,D.h))
    return (D+pairloss-q*D*pairloss).l>=0


def scout(grid=12):
    fails=set()
    for u in range(grid):
        for v in range(grid):
            q=box(F(u,3*grid),F(u+1,3*grid)); z=box(F(v,grid),F(v+1,grid))
            stats=data(q,z,12)
            if stats is None:
                continue
            for i,j in combinations(range(1,13),2):
                if not pair_cover(q,stats,i,j):
                    fails.add((i,j))
    print(len(fails),sorted(fails),flush=True)


def verify_long_pair():
    r,v,t=constants(F(1,16)); c=(r-F(1,2))/r**2
    assert v+2*v*v <= 11*c
    for z in range(4,16):
        lo,hi=F(z,64),F(z+1,64)
        _,v,_=constants(hi)
        A=envelope(lo,14)[12]/2
        assert A*(1+v*sqrt_hi(hi)/2)**2<=1
    assert all(2*x<=1 for x in quarter(20)[12:19])


def verify_123():
    smallest=S
    weighted_smallest=S
    for k in range(192):
        q=box(F(k,576),F(k+1,576));b=box(F(1,2))-q
        M=1-q
        U=1-(q*box(F(1,3)))+root_up(M.sq()+q*(4+b))*box(F(1,3))
        var=(M.sq()+(2+2*q)*b+b.sq())*box(F(1,9))
        gain=sum(power(M,k) for k in range(6))
        cost=sum((5-k)*power(M,4-k)*power(U,k) for k in range(5))*var
        smallest=min(smallest,(gain-cost).l)
        M=1-6*q*box(F(1,7))
        U=1-2*q*box(F(1,7))+root_up((1-2*q).sq()+q*(16+4*b))*box(F(1,7))
        var=((1-2*q).sq()+16*b+4*b.sq())*box(F(1,49))
        gain=box(F(6,7))*sum(power(M,k) for k in range(7))
        cost=sum((6-k)*power(M,5-k)*power(U,k) for k in range(6))*var
        weighted_smallest=min(weighted_smallest,(gain-cost).l)
    print("Smallest triple sixth-moment margin >=",F(smallest,S),flush=True)
    assert smallest>0 and weighted_smallest>0


def weighted_single_long():
    for i in range(256):
        q=box(F(i,2048),F(i+1,2048))
        rate=box(F(12,25))
        x=1-rate*q
        M=(1+2*power(x,12))*box(F(1,3))
        U=1+root_up(1+6*q)*box(F(1,3))
        V=(3-4*q)*box(F(1,9))
        gain=(2*rate*box(F(1,3))*sum(power(x,k) for k in range(12))
              *sum(power(M,k) for k in range(6)))
        cost=sum((5-k)*power(M,4-k)*power(U,k) for k in range(5))*V
        assert (gain-cost).l>0
    for i in range(8,16):
        bound=envelope(F(i,64),14)[12]
        assert (1+F(1,3))*bound**4<=1
    bound=max(quarter(20)[12:19])
    assert (1+F(1,3))*bound**4<=1


def weighted_short_single(q,stats,c):
    a,l,m=stats
    M=(1+2*a[c])*box(F(1,3))
    coef=[2*x for x in difference(a,0,c)]
    coef[0]=coef[0]-1
    V=variance(coef,m)*box(F(1,9))
    vt=variance(difference(a,0,c-1),m)
    U=(1+2*a[c-1]+root_up((2*a[c-1]-1).sq()+4*q*vt))*box(F(1,3))
    return (2*box(F(1,3))*l[c]*(1+M+M.sq())-(2*M+U)*V).l>=0


def prove_all():
    verify_long_pair()
    verify_123()
    weighted_single_long()
    checks=0
    refinements=0
    for u in range(24):
        lo,hi=F(u,72),F(u+1,72)
        for v in range(8):
            q=box(lo,hi)
            stats=data(q,box(F(v,8),F(v+1,8)),13)
            if stats is None:continue
            assert all(weighted_single(q,stats,c).l>=0 for c in range(4,13))
            assert all(weighted_short_single(q,stats,c) for c in (2,3))
            for i,j in combinations(range(1,13),2):
                if pair_cover(q,stats,i,j):continue
                for c in range(max(4,j+1),14):
                    assert trip_cover(q,stats,i,j,c,c==13,lo,hi),(u,v,i,j,c)
                    checks+=1
                    if trip_cover(q,stats,i,j,c,c==13,lo,hi,True):continue
                    refinements+=1
                    for uu in (2*u,2*u+1):
                        for vv in (2*v,2*v+1):
                            low,high=F(uu,144),F(uu+1,144)
                            qs=box(low,high); st=data(qs,box(F(vv,16),F(vv+1,16)),13)
                            assert st is None or trip_cover(qs,st,i,j,c,c==13,low,high,True)
    print("Verified all three distinct leg lengths;",checks,"third-leg checks.")
    print("Weighted square verified, including repeated legs;",refinements,"four-box refinements.")


if __name__=="__main__":
    prove_all()

"""Outward-rounded interval proof for fourth moments of directed rooted paths."""
from dataclasses import dataclass




S=1<<36
@dataclass(frozen=True)
class I:
    l:int
    h:int
    def __add__(a,b):
        if type(b)==int:b=cn(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return cn(b)+(-a)
    def __mul__(a,b):
        if type(b)==int:b=cn(b)
        vals=[a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h]
        return I(min(vals)//S,-((-max(vals))//S))
    __rmul__=__mul__
    def sq(a):
        raw=a*a
        return I(max(0,raw.l),raw.h)
def cn(n):return I(n*S,n*S)
def covers(k,boxes):
    q=boxes[0]
    rho=S//2-q.l
    ys=[I(max(0,x.l),min(x.h,rho)) for x in boxes[1:]]
    if any(v.h<v.l for v in ys):return True
    y=ys[-1]
    moments=[cn(1)]
    for x in ys[:-1]:moments.append(moments[-1]*x)
    al=[cn(1),cn(1)]
    losses=[cn(0),cn(0)]
    for j in range(1,k):
        loss=losses[-1]+sum(((-1)**h)*moments[h]*al[j-1-2*h] for h in range((j-1)//2+1))
        a=1-q*loss
        a=I(max(0,a.l),min(S,a.h)) # directed path theorem and nonnegativity
        if a.h<a.l:return True
        al.append(a);losses.append(loss)
    a,m=al[-2:]
    if 2*a.h<=S:return True
    # Sum by parity at spectral point i sqrt(y).
    even=cn(0);odd=cn(0)
    for l in reversed(range(0,k,2)):even=al[k-1-l]-y*even
    for l in reversed(range(1,k,2)):odd=al[k-1-l]-y*odd
    v=even.sq()+y*odd.sq()
    factor=3*m.sq()+4*a*m+4*a.sq()
    deficit=losses[-1]*(1+m+m.sq()+m*m.sq())
    return (deficit-factor*v).l>=0

def solve(k,limit=1000000):
    init=[I(0,S//2)]*((k-2)//2+2) # q, moment ratios through floor((k-2)/2), and y
    todo=[init];checked=0
    while todo:
        nodes=todo.pop()
        if covers(k,nodes):continue
        checked+=1
        if checked>limit:return False,checked,nodes
        weights=[8*64]+[4*64//(2**i) for i in range(len(nodes)-2)]+[3*64]
        j=max(range(len(nodes)),key=lambda i: (nodes[i].h-nodes[i].l)*weights[i])
        a,b=nodes[j].l,nodes[j].h
        if b-a<=1:return False,checked,nodes
        mid=(a+b)//2
        for x in (I(a,mid),I(mid,b)):
            child=nodes.copy();child[j]=x;todo.append(child)
    return True,checked
if __name__=='__main__':
    for k in range(5,10):print(k,solve(k),flush=True)


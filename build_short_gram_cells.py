"""Generate the dyadic subdivisions for the short Gram proof in Lean.

The generator proposes a partition only. Lean checks every resulting leaf
against its fixed-point implementation before using it.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

S = 1 << 36
ZERO = (0, 0)
ONE = (S, S)


def rat(lo, hi=None):
    lo = F(lo)
    hi = lo if hi is None else F(hi)
    return (lo*S).__floor__(), (hi*S).__ceil__()


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def mul(x, y):
    p = [x[0]*y[0], x[0]*y[1], x[1]*y[0], x[1]*y[1]]
    return min(p)//S, -((-max(p))//S)


def sq(x):
    a, b = mul(x, x)
    return max(0, a), b


def power(x, t):
    out = ONE
    for _ in range(t):
        out = mul(x, out)
    return out


def series(p, values, off):
    out = ZERO
    for i, a in enumerate(p):
        out = add(out, mul(a, values[off+i]))
    return out


def fields(q, signed, word):
    l, p = ZERO, []
    for b in reversed(word):
        d = series(p, signed, 0)
        v = sub(ONE, mul(q, l))
        if b:
            l, p = add(l, d), [v] + p
        else:
            l, p = sub(l, d), [neg(v)] + [neg(z) for z in p]
    return l, p


def gram(p, r, sm):
    return series(p, [series(r, sm, i) if i%2 == 0 else neg(series(r, sm, i))
                      for i in range(len(p))], 0)


@lru_cache(maxsize=20000)
def margin(t, high, q, z, w):
    b = sub(rat(F(1, 2)), q)
    mu = mul(b, z)
    eta = add(mu, mul(sub(b, mu), w))
    ratio = (eta[0], b[1])
    m = [ONE, mu, mul(mu, eta)]
    for _ in range(2*t):
        m.append(mul(m[-1], ratio))
    sm = [(ZERO if i%2 else (m[i//2] if i%4==0 else neg(m[i//2]))) for i in range(4*t+4)]
    rows = [fields(q, sm, [False]*i)[1] for i in range(t+1)]
    l, _ = fields(q, sm, [False]*t+[True]*t)
    v = gram(rows[t], rows[t], sm)
    n = t-1
    tr = ZERO
    c2 = ZERO
    for i in range(t):
        ti = series(rows[n-i], sm, t+i)
        tr = add(tr, ti if i%2==0 else neg(ti))
        for j in range(t):
            g = gram(rows[n-j], rows[n-i], sm)
            c2 = add(c2, mul(sm[i+j] if j%2==0 else neg(sm[i+j]), g))
    hs = add(add(mul(power(b,n),sub(ONE,mul(rat(2),q))),mul(mul(rat(2),q),tr)),mul(sq(q),c2))
    upper = add(add(sub(ONE,mul(q,l)),mul(q,v)),hs)
    base = rat(F(87,100)) if high else add(sub(ONE,mul(rat(F(712,1000)),q)),mul(rat(F(1,5)),sq(q)))
    target = mul(power(base,2*t-7),sub(ONE,mul(rat(F(9,25)),sub(ONE,base))))
    return target[0]-upper[1]


LOW = [F(1189,10000),F(131,1000),F(1087,7500),F(1219,7500),F(1127,6000),F(1073,5000)]
DIM = ['q','z','w']


def generate(t, high):
    q = rat(F(23,100),F(1,3)) if high else rat(LOW[t-4],F(23,100))
    root = (q, (0,S), (0,S))
    def visit(box,depth):
        if margin(t,high,*box)>=0:
            return 'e',1,depth
        assert depth<60,(t,high,box)
        best=None
        for k, (l,h) in enumerate(box):
            m=(l+h)//2
            if l==m: continue
            children=[box[:k]+(v,)+box[k+1:] for v in ((l,m),(m,h))]
            scores=[margin(t,high,*c) for c in children]
            # Prioritize the total negative excess, then the worst child.
            key=(sum(min(0,v) for v in scores),min(scores),-k)
            if best is None or key>best[0]: best=key,k,children
        _,k,children=best
        a,ca,da=visit(children[0],depth+1)
        b,cb,db=visit(children[1],depth+1)
        return DIM[k]+a+b,ca+cb,max(da,db)
    return visit(root,0)


def render(case, t, high, code, fixed=None, title=None):
    chars = iter(code)
    def parse():
        dim = next(chars)
        if dim == 'e':
            return ('e', None, None, 1)
        a, b = parse(), parse()
        return (dim, a, b, a[3]+b[3])
    tree = parse()
    assert next(chars, None) is None
    lo, hi = (F(23,100), F(1,3)) if high else (LOW[t-4], F(23,100))
    root = fixed or (rat(lo, hi), (0,S), (0,S))
    args = f'{str(high).lower()} {t-1}'
    def show(node):
        dim, a, b, _ = node
        return 'e' if dim == 'e' else f'({dim} {show(a)} {show(b)})'
    def show_cube(box):
        return '⟨' + ','.join(f'⟨{a},{b}⟩' for a,b in box) + '⟩'
    chunks = []
    def emit(node, box):
        dim, a, b, size = node
        if size <= 5:
            idx = len(chunks)
            chunks.append(f'private def tree{idx} : Tree := {show(node)}\n'
                          f'private theorem ok{idx} : verify {args} tree{idx} {show_cube(box)}=true := by\n'
                          '  decide +kernel\n')
            return f'tree{idx}',f'ok{idx}'
        k = DIM.index(dim)
        l,h = box[k]
        m = (l+h)//2
        la, lp = emit(a, box[:k]+((l,m),)+box[k+1:])
        ra, rp = emit(b, box[:k]+((m,h),)+box[k+1:])
        return f'({dim} {la} {ra})', f'(verify_{dim} {lp} {rp})'
    tree_expr, proof = emit(tree, root)
    title = title or f'GramData{case.title()}'
    root_expr = show_cube(root) if fixed else f'(root ({lo}) ({hi}))'
    transport = '' if fixed else f'  rw [show root ({lo}) ({hi})={show_cube(root)} by decide +kernel]\n'
    delim = '\n'
    return f'''import GramCells

/-! Generated by build_short_gram_cells.py. Each small subtree is evaluated
by the Lean kernel. Adjacent children share their splitting endpoint. -/
namespace ChenLin.{title}
open ChenLin.GramCells Tree
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async {str(case == "low8").lower()}

{delim.join(chunks)}
def table : Tree := {tree_expr}

theorem checked : verify {args} table {root_expr}=true := by
{transport}  unfold table
  exact {proof}

#print axioms checked
end ChenLin.{title}
'''


def emit_large(output, tree):
    """The largest table has eight independently rebuildable subregions."""
    chars = iter(tree)
    parts = []
    def subtree():
        d = next(chars)
        return d if d=='e' else d+subtree()+subtree()
    def split(box, depth):
        if depth==3:
            code = subtree()
            name = 'GramDataLow9Part'+str(len(parts))
            parts.append(name)
            (output/(name+'.lean')).write_text(render('low9',9,False,code,box,name),encoding='utf-8')
            return name+'.table',name+'.checked'
        d = next(chars)
        assert d!='e'
        k = DIM.index(d)
        l,h = box[k]
        m = (l+h)//2
        a,ap=split(box[:k]+((l,m),)+box[k+1:],depth+1)
        b,bp=split(box[:k]+((m,h),)+box[k+1:],depth+1)
        return f'({d} {a} {b})',f'(verify_{d} {ap} {bp})'
    root=(rat(LOW[-1],F(23,100)),(0,S),(0,S))
    table,proof=split(root,0)
    assert next(chars,None) is None
    root_expr='⟨' + ','.join(f'⟨{a},{b}⟩' for a,b in root) + '⟩'
    source=''.join('import '+part+'\n' for part in parts)+f'''
namespace ChenLin.GramDataLow9
open ChenLin.GramCells Tree
def table : Tree := {table}
theorem checked : verify false 8 table (root (1073/5000) (23/100))=true := by
  rw [show root (1073/5000) (23/100)={root_expr} by decide +kernel]
  unfold table
  exact {proof}
#print axioms checked
end ChenLin.GramDataLow9
'''
    (output/'GramDataLow9.lean').write_text(source,encoding='utf-8')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--length',type=int,nargs='+',default=list(range(4,10)))
    parser.add_argument('--regime',choices=['low','high','both'],default='both')
    parser.add_argument('--output',type=Path)
    parser.add_argument('--from-trees',type=Path,help='Reuse raw generator output')
    args=parser.parse_args()
    for high in [False,True]:
        if (args.regime=='high' and not high) or (args.regime=='low' and high): continue
        for t in args.length:
            if high and t>7: continue
            case=('high' if high else 'low')+str(t)
            if args.from_trees:
                tree=(args.from_trees/(case+'.tree')).read_text(encoding='ascii')
            else:
                tree,count,depth=generate(t,high)
                print(case,count,depth,flush=True)
            if args.output:
                args.output.mkdir(parents=True,exist_ok=True)
                if case=='low9':
                    emit_large(args.output,tree)
                else:
                    (args.output/('GramData'+case.title()+'.lean')).write_text(render(case,t,high,tree),encoding='utf-8')




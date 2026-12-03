"""Rebuild the untrusted dyadic witnesses checked by FrozenBoxCheck.lean."""

from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path

SCALE = 2**52
BOXES = [
    (F(9, 32), F(5, 16), F(3, 4), F(1), 14),
    (F(1, 4), F(9, 32), F(7, 8), F(1), 40),
    (F(1, 4), F(9, 32), F(3, 4), F(7, 8), 29),
    (F(1, 4), F(5, 16), F(1, 2), F(3, 4), 25),
    (F(1, 4), F(5, 16), F(0), F(1, 2), 17),
]


def bound(lo, hi=None):
    return floor(lo*SCALE), ceil((lo if hi is None else hi)*SCALE)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[1], -a[0]


def mul(a, b):
    products = [x*y for x in a for y in b]
    return min(products)//SCALE, -(-max(products)//SCALE)


def convolution(a, d):
    v = bound(0)
    for x, y in zip(a, reversed(d)):
        v = add(v, mul(x, y))
    return v


def table(ql, qh, xl, xh, stop):
    bl, bh = F(1, 2)-qh, F(1, 2)-ql
    ml, mh = bl*xl, bh*xh
    q0, nu = (ql+qh)/2, (ml+mh)/2
    dq = bound(ql-q0, qh-q0)
    e = mul(bound(ql, qh), bound(ml-nu, mh-nu))
    j0 = mul(bound(ql, qh), add(bound(nu**2), mul(bound(bl-2*nu, bh-2*nu), bound(ml, mh))))
    js = [(0, max(0, j0[1]))]
    for _ in range(stop//2):
        js.append(mul(js[-1], bound(0, bh)))
    A, C, D, AD, CD = [], [], [], [], []
    for n in range(stop):
        v = bound(int(n == 0))
        if n >= 1:
            v = add(v, A[n-1])
        if n >= 2:
            v = add(v, neg(mul(bound(q0+nu), A[n-2])))
        if n >= 3:
            v = add(v, mul(bound(nu), A[n-3]))
        A.append(v)
        C.append(add(v, neg(mul(bound(nu), C[n-2]))) if n >= 2 else v)
        p = add(v, mul(bound(nu), A[n-2])) if n >= 2 else v
        v = p
        if n >= 2:
            v = add(v, neg(mul(dq, AD[n-2])))
        if n >= 4:
            v = add(v, mul(e, CD[n-4]))
        if n >= 6:
            for j in range((n-6)//2+1):
                term = mul(js[j], CD[n-6-2*j])
                v = add(v, term if j % 2 else neg(term))
        D.append((max(0, v[0]), min(SCALE, v[1])))
        AD.append(convolution(A, D))
        CD.append(convolution(C, D))
    return zip(A, C, D, AD, CD)


def integer(z):
    return str(z) if z >= 0 else f"({z})"


def main():
    lines = ["import FrozenBoxBase", "", "/-! Generated dyadic witnesses; the checker verifies each row. -/",
             "namespace ChenLin.FrozenBox", ""]
    for i, args in enumerate(BOXES):
        ql, qh, xl, xh, _ = args
        lines.append(f"def box{i} : Box := ⟨{ql}, {qh}, {xl}, {xh}⟩")
        lines.append(f"def tab{i} : Table := #[")
        rows = []
        for row in table(*args):
            fields = [f"dy {integer(lo)} {integer(hi)}" for lo, hi in row]
            rows.append("  ⟨"+", ".join(fields)+"⟩")
        lines.extend([",\n".join(rows), "]", ""])
    lines.append("end ChenLin.FrozenBox")
    Path(__file__).with_name("FrozenBoxTables.lean").write_bytes(("\n".join(lines)+"\n").encode("utf-8"))


if __name__ == "__main__":
    main()

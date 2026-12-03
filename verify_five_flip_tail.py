"""Uniform high-variance path envelope for the five-flip calculation."""

from fractions import Fraction as F
from fourth_moment_intervals import I, S, cn
from spider_spectral_cases import box
from verify_path_large_q import model


BASE = box(F(7937, 10000))
TOP = 44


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


def verify():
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


if __name__ == "__main__":
    verify()

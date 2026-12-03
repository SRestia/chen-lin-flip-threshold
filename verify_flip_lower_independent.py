"""Independent certificates for the high-q path means in the flip-limit proof."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


DEN = 1 << 60
CAP = 46


@dataclass(frozen=True)
class Ball:
    lower: int
    upper: int

    @classmethod
    def cover(cls, left, right=None):
        left = F(left)
        right = left if right is None else F(right)
        return cls((left * DEN).__floor__(), (right * DEN).__ceil__())

    def __add__(a, b):
        return Ball(a.lower + b.lower, a.upper + b.upper)

    def __sub__(a, b):
        return Ball(a.lower - b.upper, a.upper - b.lower)

    def __mul__(a, b):
        ends = [x * y for x in (a.lower, a.upper) for y in (b.lower, b.upper)]
        return Ball(min(ends) // DEN, -((-max(ends)) // DEN))

    def center(a):
        return F(a.lower + a.upper, 2 * DEN)


ZERO, ONE = Ball.cover(0), Ball.cover(1)


def conv_at(a, b, k):
    return sum((a[i] * b[k - i] for i in range(k + 1)), ZERO)


def coeff(seq, i):
    return seq[i] if i >= 0 else ZERO


def atom(q, mu):
    """Bound the exact quotient against the inverse cubic at its rational midpoint."""
    qq, mm = q.center(), mu.center()
    center = [F(1)]
    for n in range(1, CAP):
        a = center[n - 1]
        if n >= 2:
            a -= (qq + mm) * center[n - 2]
        if n >= 3:
            a += mm * center[n - 3]
        center.append(a)
    center = [Ball.cover(v) for v in center]
    dq, dm = q - Ball.cover(qq), mu - Ball.cover(mm)
    correction = []
    ds, bs = [], []
    for n in range(CAP):
        v2, v3 = coeff(center, n - 2), coeff(center, n - 3)
        correction.append(dq * v2 + dm * (v2 - v3))
        # (1+correction) D=(1+mu z²)/T_center.
        value = center[n] + mu * v2
        for i in range(2, n + 1):
            value = value - correction[i] * ds[n - i]
        ds.append(value)
        # Compute D/(1+mu z²)² using two independent first-order recurrences.
    once = []
    for n, value in enumerate(ds):
        once.append(value - mu * coeff(once, n - 2))
        bs.append(once[n] - mu * coeff(bs, n - 2))
    return ds, bs


def certificate(q, lam):
    beta = Ball.cover(F(1, 2)) - q
    mu = beta * lam
    upper_variance = (mu * (beta - mu)).upper
    js = [Ball(0, max(0, upper_variance))]
    for _ in range(CAP // 2):
        js.append(js[-1] * beta)
    ds, bs = atom(q, mu)
    actual, inner = [], []
    positive = True
    # Only the constant 0.798 is needed for the actual high-q singular-norm bound.
    rate = F(399, 500)
    for n in range(CAP):
        j = n - 6
        top = ds[n]
        if j >= 0:
            outer = ZERO
            for h in range(j // 2 + 1):
                v = js[h] * inner[j - 2 * h]
                outer = outer + v if h % 2 == 0 else outer - v
            top = ds[n] - q * outer
            positive &= bs[j].lower >= 0
            if j >= 2:
                positive &= actual[j].lower >= (beta * actual[j - 2]).upper
        hi = min(DEN, ds[n].upper if positive else DEN, top.upper)
        lo = max(0, top.lower)
        assert lo <= hi
        actual.append(Ball(lo, hi))
        inner.append(conv_at(bs, actual, n))
        if n:
            if F(hi, DEN) > rate ** (n - 1):
                return 0
            if 2 * F(hi, DEN) <= rate ** (n + 1):
                return n + 1
    return 0


def roots(value):
    scale = 10**11
    floor = isqrt((value * scale**2).__floor__())
    return F(floor, scale), F(floor + 1, scale)


def tail_cell(left, right, near):
    beta = min(F(637, 1000)**2, F(1, 2) - left)
    rho = min(F(637, 1000), roots(beta)[1])
    small_g = (1 + roots(1 - 4 * right)[0]) / 2
    u = small_g**2
    short_square = (1 + beta / u) / u
    long_square = min(short_square, max(
        1 / u, (1 + beta / u) * (1 - beta + beta**2 / u)**2 / u
    ))
    small_c, large_c = F(711, 1000), F(712, 1000)
    if not near:
        for number in range(1000, 710, -1):
            c = F(number, 1000)
            if 1 - c * (1 + beta) + c * left * (2*c - 1 - c*c*right) >= 0:
                break
        else:
            raise AssertionError("no cubic-certified rate")
        small_c = large_c = c
        assert c >= F(712, 1000) - left / 5
    r_floor = 1 - large_c * right
    assert r_floor > rho
    infinity = right * roots(short_square)[1] / (r_floor - rho)
    w = F(712, 1000) - left / 5
    log_cost = w + w*w*right / (2*(1-w*right))
    p_low = F(84, 25)
    for k in range(4, 26):
        bottom = max(
            infinity + (rho/r_floor)**(k-1) * max(F(0), rho-infinity),
            right * long_square,
        )
        exponent = ((p_low-1)*small_c if near else
                    (k-1)*(small_c+small_c**2*left/2)-(k-p_low)*log_cost)
        rise = exponent + exponent**2*left/2
        l0 = 1+left*rise
        if exponent > 0 and l0 >= bottom and rise*(l0-bottom) >= long_square:
            return k
    raise AssertionError((left, right))


def main():
    todo = [(F(1, 4), F(1, 3), F(0), F(1))]
    hist = Counter()
    while todo:
        l, h, a, b = todo.pop()
        length = certificate(Ball.cover(l, h), Ball.cover(a, b))
        if length:
            hist[length] += 1
        elif 10 * (h - l) > b - a:
            mid = (l + h) / 2
            todo.extend(((l, mid, a, b), (mid, h, a, b)))
        else:
            mid = (a + b) / 2
            todo.extend(((l, h, a, mid), (l, h, mid, b)))
    print("independent constant rate 399/500:", sum(hist.values()), "closed boxes")
    print("cut lengths:", sorted(hist.items()))
    for l, h, n, near in ((F(0), F(1, 100), 32, True),
                          (F(1, 100), F(23, 100), 600, False)):
        cuts = Counter(tail_cell(l+(h-l)*i/n, l+(h-l)*(i+1)/n, near) for i in range(n))
        print("long-tail endpoint spectral bound:", l, h, sorted(cuts.items()))


if __name__ == "__main__":
    main()

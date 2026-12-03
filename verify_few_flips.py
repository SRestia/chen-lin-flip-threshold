"""Exact 2-by-2 majorants for paths with fewer than one flip per five edges."""

from fractions import Fraction as F
from math import isqrt


def sqrt_bounds(x):
    scale = 10**8
    lower = isqrt(x.numerator * scale**2 // x.denominator)
    return F(lower, scale), F(lower + 1, scale)


def verify():
    top = F(47, 200)
    cells = 1000
    for i in range(cells):
        lo, hi = top * i / cells, top * (i + 1) / cells
        rho = min(F(637, 1000), sqrt_bounds(F(1, 2) - lo)[1])
        # Largest local decay rate certified by the cubic coefficient test.
        def legal(a):
            return 1-a-a*rho**2+a*lo*(2*a-1-a*a*hi) >= 0
        low, high = 711, 1001
        assert legal(F(low, 1000))
        while high - low > 1:
            mid = (low + high) // 2
            if legal(F(mid, 1000)):
                low = mid
            else:
                high = mid
        c = F(low, 1000)
        g = (1 + sqrt_bounds(1 - 4 * hi)[0]) / 2
        h2 = (1 + (rho / g)**2) / g**2
        h = sqrt_bounds(h2)[1]
        lower_r = 1 - c * hi
        upper_r = 1 - c * lo
        assert lower_r > rho
        d2 = max((rho**2 + hi * h) / lower_r, hi * h / (lower_r-rho), hi * h2)
        # Both matrices are dominated by positive semidefinite choices.
        d1 = max(rho, hi)
        lower_lambda = 1 / upper_r**4
        lower_loss = c * sum(upper_r**j for j in range(4)) / upper_r**4
        for diagonal, variance in ((d1, F(1)), (d2, h2)):
            assert lower_lambda > diagonal
            assert lower_loss * (lower_lambda - diagonal) >= variance
    r0 = F(7937, 10000)
    assert 2 * r0**3 < 1
    # H(z)-D_beta(z) has nonnegative coefficients when this cubic is >=0.
    # For q between top and 1/4 the cubic only increases at fixed r0.
    beta = F(1, 2) - top
    assert r0**3-r0**2+(top+beta)*r0-beta >= 0
    print(cells, "rational intervals certify n >= 5r+1 for q <= 1/4.")


if __name__ == "__main__":
    verify()

"""Finite positivity and path cutoff for 1/4 <= q <= 1/3."""

from fractions import Fraction
from fourth_moment_intervals import I, S, cn
from spider_spectral_cases import box
from verify_root_three import data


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


def certifies(q, lam):
    stats = data(q, lam, LIMIT)
    if stats is None:
        return -1
    actual = stats[0]
    beta = box(Fraction(1, 2)) - q
    means, quotients = model(q, beta * lam)
    base = 1 - box(Fraction(5, 7)) * q
    low = [cn(1)]
    for _ in range(LIMIT):
        low.append(low[-1] * base)
    valid_prefix = True
    use_model = True
    for j in range(1, LIMIT):
        k = j - 6
        if k >= 0:
            use_model = use_model and quotients[k].l >= 0
            if k >= 2:
                use_model = use_model and actual[k].l >= (beta * actual[k - 2]).h
        hi = min(actual[j].h, means[j].h) if use_model else actual[j].h
        valid_prefix = valid_prefix and hi <= low[j - 1].l
        if not valid_prefix:
            return 0
        if 2 * hi <= low[j + 1].l:
            return j + 1
    return 0


def verify():
    lo = Fraction(1, 4)
    hi = Fraction(1, 3)
    pending = [(box(lo, hi), box(Fraction(0), Fraction(1)))]
    histogram = {}
    attempts = 0
    while pending:
        q, lam = pending.pop()
        attempts += 1
        length = certifies(q, lam)
        if length:
            histogram[length] = histogram.get(length, 0) + 1
            continue
        axes = (q, lam)
        k = 0 if (q.h - q.l) * 6 > lam.h - lam.l else 1
        old = axes[k]
        z = (old.l + old.h) // 2
        assert old.l < z < old.h, (q, lam)
        for part in (I(old.l, z), I(z, old.h)):
            pending.append((part, lam) if k == 0 else (q, part))
    print("Checked", attempts, "binary subdivision nodes.")
    print("Verified boxes, grouped by the length of the block:", sorted(histogram.items()))


if __name__ == "__main__":
    verify()

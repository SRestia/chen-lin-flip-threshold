"""Verify the finite part of the two-candidate result, using standard-library rationals."""

from fractions import Fraction as F


def perturbation_coefficient(vertex_phases, frequency_squared):
    n = len(vertex_phases) - 1
    coefficient = F(0)
    for k in range(n // 2, 0, -1):
        interval_sum = sum(
            vertex_phases[i] * vertex_phases[i + 2 * k]
            for i in range(n - 2 * k + 1)
        )
        coefficient = -frequency_squared * coefficient - interval_sum
    return coefficient


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions.")
    # The main certificate proves a=4/pi^2 belongs to [lo,hi].
    lo, hi = F(40528, 100000), F(40529, 100000)
    delta_lo, delta_hi = (1 - hi) / 2, (1 - lo) / 2
    b_lo = (-1 + 5 * lo - hi**2 + lo**3) / (2 * (1 - lo**2))
    b_hi = (-1 + 5 * hi - lo**2 + hi**3) / (2 * (1 - hi**2))
    assert F(29, 100) < delta_lo < delta_hi < F(30, 100)
    assert F(1, 2) < b_lo < b_hi < F(3, 5)
    assert delta_hi + b_hi < F(86, 100)
    assert (15 * 16 + 17) * F(1, 2)**15 < F(1, 100)

    counts = []
    least = None
    for n in range(2, 100):
        lower_target = n * delta_lo + b_lo
        allowed = lower_target.numerator // lower_target.denominator + 1
        flip_slots = set(range(0, min(2 * allowed, n - 1), 2))
        if n == 3:
            flip_slots = {0, 1}
        if n == 8:
            flip_slots = {1, 3, 5}
        phases = [1, 1]
        for j in range(n - 1):
            phases.append(phases[j] * (-1 if j in flip_slots else 1))
        arc_signs = [left * right for left, right in zip(phases, phases[1:])]
        flips = sum(x != y for x, y in zip(arc_signs, arc_signs[1:]))
        assert flips == len(flip_slots) <= allowed
        coefficient = perturbation_coefficient(phases, lo)
        assert coefficient > 0, n
        if least is None or coefficient < least[0]:
            least = (coefficient, n)
        counts.append(n)
    assert len(counts) == 98
    assert least[0] > F(1, 100)
    print("Verified finite witnesses for all 98 edge counts from 2 through 99.")
    print("Every coefficient is greater than 1/100; minimum at n =", least[1])
    print("Verified the rational constants in the n >= 100 geometric error bound.")


if __name__ == "__main__":
    main()

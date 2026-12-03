"""Exact loopless tournament witnesses for the Chen--Lin upper bound.

The integer table counts outgoing neighbours in each fibre. The vertex-level
orientation is specified by arc(). Neither a probability estimate nor a
perturbative sign test enters the final integer comparison.
"""
from itertools import product

# Integer samples of a near-first Fourier mode. Only the integers below enter
# verification. The fibre size is deliberately large to preserve tiny margins.
HEIGHTS = (1000, 980, 919, 821, 689, 529, 347, 151, -51, -251, -440,
           -612, -759, -874, -954, -995, -995, -954, -874, -759, -612,
           -440, -251, -51, 151, 347, 529, 689, 821, 919, 980)
FIBRE = 10**15 + 1


def neighbours(heights, size):
    n = len(heights)
    assert n % 2 == size % 2 == 1
    counts = [[0] * n for _ in range(n)]
    for i in range(n):
        counts[i][i] = size // 2
        for j in range(i + 1, n):
            sign = 1 if j - i <= n // 2 else -1
            # W_ij = (1 + 999/1000 * C_ij + (h_i-h_j)/4000000)/2.
            numerator = 4_000_000 + 3_996_000 * sign + heights[i] - heights[j]
            assert 0 <= numerator <= 8_000_000
            counts[i][j] = size * numerator // 8_000_000
            counts[j][i] = size - counts[i][j]
    return counts


def arc(counts, size, v, w):
    i, a = divmod(v, size)
    j, b = divmod(w, size)
    if i == j:
        return 0 < (b - a) % size <= size // 2
    if i < j:
        return (b - a) % size < counts[i][j]
    return (a - b) % size >= counts[j][i]


def word(n, r):
    # Adjacent signs change at positions 0, 2, ..., 2r-2.
    assert 2 * r <= n
    signs = [True]
    for i in range(n - 1):
        signs.append(not signs[-1] if i < 2 * r and i % 2 == 0 else signs[-1])
    assert sum(a != b for a, b in zip(signs, signs[1:])) == r
    return signs


def count_hom(counts, size, signs):
    profile = [1] * len(counts)
    incoming = list(zip(*counts))
    for forward in reversed(signs):
        matrix = counts if forward else incoming
        profile = [sum(a * b for a, b in zip(row, profile)) for row in matrix]
    return size * sum(profile)


def check_small():
    size = 5
    counts = neighbours((10, -5, -5), size)
    order = size * len(counts)
    for i, j in product(range(order), repeat=2):
        assert arc(counts, size, i, j) + arc(counts, size, j, i) == (i != j)
    for signs in product([True, False], repeat=3):
        brute = sum(all(arc(counts, size, v, w) if s else arc(counts, size, w, v)
                        for v, w, s in zip(p, p[1:], signs))
                    for p in product(range(order), repeat=4))
        assert count_hom(counts, size, signs) == brute


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_small()
    counts = neighbours(HEIGHTS, FIBRE)
    order = FIBRE * len(counts)
    for n, r in [(10, 4), (32, 11), (64, 20), (100, 31), (200, 61), (256, 78)]:
        hom = count_hom(counts, FIBRE, word(n, r))
        denominator = order ** (n + 1)
        excess = (hom << n) - denominator
        assert excess > 0, (n, r)
        # Report a rigorous rational lower bound on the normalized excess.
        print(f"n={n}, r={r}, normalized excess >= {excess * 10**12 // denominator}/10^12")
    print(f"Host order {order}. All six exact integer comparisons passed.")


if __name__ == "__main__":
    main()

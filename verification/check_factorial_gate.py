"""Extra empirical check only, not a substitute for Lean or all-n proof."""
from math import factorial, isqrt
import sys

limit = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
assert limit >= 80
excluded_sums = 0
nontrivial_lengths = 0
max_excess = 0
c = factorial(2)
for n in range(3, limit + 1):
    b = n * (n - 1) // 2
    t = b + n
    d = c * n
    for k in range(n, b + 1):
        if c * k % (b + k) == 0:
            break
        assert d % (b + k), (n, k, b + k)
        excluded_sums += 1
        d *= k + 1
    else:
        raise AssertionError(('no admissible canonical k', n))
    e = k - n
    max_excess = max(max_excess, e)
    nontrivial_lengths += e > 0
    if n >= 80 and n % 2 == 0:
        m = n // 2
        r = (1 + isqrt(1 + 2 * m)) // 2
        assert 2 * r * (r - 1) <= m < 2 * r * (r + 1)
        e0 = m - 2 * r * (r - 1)
        assert 0 <= e <= e0 and 4 * e0 <= n
        assert c % (t + e0) == 0
    c *= n
print(f"Passed n=3..{limit}: {excluded_sums} smaller sums excluded, "
      f"{nontrivial_lengths} nontrivial lengths, maximum excess {max_excess}.")

"""Independent canonical-candidate and factorial obstruction; no dependencies."""
from math import factorial
from pathlib import Path
import csv
import sys

def certify(bound=79):
    nrow = ncandidate = nforced = 0
    rows = []
    maximum = 0
    for n in range(3, bound + 1):
        base = n * (n - 1) // 2
        f = factorial(n - 1)
        # k=base is a witness (n>=3); never loop without a certified limit.
        top = next(j for j in range(n, base + 1) if (f * j) % (base + j) == 0)
        assert n <= top and (base + top) > 0 and (f * top) % (base + top) == 0
        nrow += 1
        ncandidate += top != n
        maximum = max(maximum, top-n)
        for k in range(n, top):
            s = base + k
            rem = factorial(k) % s
            assert rem != 0, (n,k,top)
            rows.append((n,top,k,s,rem))
            nforced += 1
    return rows,(nrow,ncandidate,nforced,maximum)

if __name__=='__main__':
    upto = int(sys.argv[1]) if len(sys.argv)>1 else 79
    rows,counts=certify(upto)
    if len(sys.argv)>2:
        with Path(sys.argv[2]).open('w',newline='') as file:
            w=csv.writer(file);w.writerow(['n','candidate','excluded_k','sum','k_factorial_mod_sum'])
            w.writerows(rows)
    print(f'3 <= n <= {upto}: {counts[0]} lengths; {counts[1]} nontrivial; '
          f'{counts[2]} excluded sums; max excess {counts[3]}; all excluded sums do not divide k!.')

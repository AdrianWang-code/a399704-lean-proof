"""Independent small-order A399704 certificate; no dependencies, Python 3.8+."""
from math import factorial, gcd, isqrt, prod

def primes(N):
    out=[]
    for x in range(2,N+1):
        if all(x%p for p in out if p*p<=x): out.append(x)
    return out

def enumerate_at_sum(n,S):
    """Inductively enumerate all increasing n-tuples at the fixed sum S."""
    def go(left,start,target,prefix):
        if left==1:
            if start<=target: yield tuple(prefix+[target])
            return
        maxfirst=(target-left*(left-1)//2)//left
        for x in range(start,maxfirst+1):
            yield from go(left-1,x+1,target-x,prefix+[x])
    yield from go(n,1,S,[])

def verify():
    exceptional=[]
    smaller=0
    for n in range(3,25):
        F=factorial(n-1); T=n*(n+1)//2
        j=next(j for j in range(T-2*n+1) if not F*(n+j)%(T+j))
        bad=[]
        for e in range(j):
            S=T+e; p=next(p for p in primes(S) if not S%p and p>n+e)
            assert all(prod(x)%S for x in enumerate_at_sum(n,S))
            bad.append((S,p))
        if j: exceptional.append((n,j,bad))
        smaller+=len(bad)
        # Actual candidate qualifies; every smaller sum excluded by its large p.
        assert F*(n+j)%(T+j)==0 and len(bad)==j
    print("n, canonical excess, (smaller sum, prime > all entries)")
    for line in exceptional: print(*line)
    print("small n checked: 3..24; distinct excluded sums:",smaller)
    assert smaller==18

if __name__=='__main__': verify()

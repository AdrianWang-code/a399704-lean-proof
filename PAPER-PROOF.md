# Independent audit: the three extrema in A399704

Source checked: Markus Sigg, [OEIS A399704](https://oeis.org/A399704), offset 3. The
entry defines the least integer a ≥ n satisfying (B+a) | F a, where
B=n(n−1)/2 and F=(n−1)!. It conjectures simultaneous minima, not unique minima.
These mathematical audit notes make no claim about priority or refereeing; the Lean verification is recorded separately.

Let T=n(n+1)/2 and J=a−n. A candidate at excess j qualifies exactly when T+j
divides F(n+j). Existence follows by taking a=B (2|F). If a legal tuple has
sum S, order its distinct positive entries x₁<⋯<xₙ. Then xᵢ≥i, e:=S−T≥0,
and xₙ≤n+e. Write P for its product. It suffices to prove e≥J.

For odd n, (n+1)/2 and n are distinct integers in [1,n], hence T divides n!
and J=0. For n≤24 the independent script `verification/check_certificates.py` explicitly
gives J, checks qualification at J, and exhibits for each e<J a prime divisor
of T+e greater than n+e, hence necessarily absent from the tuple's product.
There are seven exceptional n and 18 distinct smaller sums. In particular this
does not rely on the assumption that a Python tuple generator did not miss a case.

**Cap for even n≥25.** Put n=2m and choose maximal r with 2r(r−1)≤m.
Since m≥12 we have r≥3. Maximality gives m<2r(r+1)≤4r(r−1), so
0≤j:=m−2r(r−1)≤m/2=n/4. The positive integers 2, m−r+1, and m+r are
strictly increasing and ≤n−1: indeed r≥3 gives 2r(r−1)≥4r, and consequently
r≤m/4. Their product is T+j, thus T+j divides F. Therefore J≤j≤n/4.

Assume a legal tuple at e<J. Then 4e<n, xₙ≤n+e<5n/4, T≤S<n². Since S
does not divide F(n+e), it cannot divide F. Some prime p has v_p(S)>v_p(F);
this follows by comparison of prime exponents (equivalently the fundamental
theorem of arithmetic), not simply because p divides S but not F.

**All primes p≤(n−1)/2 ruled out.** Set h=floor((n−1)/p)≥2, so
n≤(h+1)p, and p^h divides F (the h numbers p,2p,…,hp occur in F).
For h=2,3,4,5,6, the bound n≥25 implies p≥9,7,5,5,4 respectively, and hence
p^(h−1)≥(h+1)^2. For h≥7, 2^(h−1)≥(h+1)^2 by induction from h=7:
2(h+1)^2−(h+2)^2=h²−2≥0. Thus p^(h+1)≥n²>S, incompatible with the
choice of p.

**All primes (n−1)/2<p<n ruled out.** Then p≥m and p divides F, so p²|S.
If p=m, then 2p²<S<3p². If p≥m+1, then S<2(m+1)^2≤2p², so actually S=p².
In this last case (2p)^2=4S≥2n(n+1)>(5n/4)^2. Every tuple entry is therefore
strictly less than 2p, and the only positive multiple of p that can occur is p
itself. Since the entries are distinct, p² cannot divide P. This contradicts S|P.

**Large prime interpolation (the version used in the Lean source).** Since n
is even and ≥25, p does not equal n; thus n<p. As p|S|P, there is a tuple entry
divisible by p and p≤n+e. Put S=pℓ. We have 2ℓ≤n because
2S=n(n+1)+2e<(n+1)²≤p(n+1). On the other hand n<2ℓ+e: multiplying through by p,
np≤n(n+e)=n²+ne≤n²+pe<2S+pe. Define u=(p+1)/2 and v=2ℓ−1 (p is odd).
Then v<n. Also v≥n−e>(n+e+1)/2≥u because n−3e>1. Finally ℓ≤u from
2ℓ≤n<p, while 2(ℓ+e)≥n+1+e≥p+1, giving u≤ℓ+e. Expansion gives
uv+u=S+ℓ. Hence T≤uv≤S and uv|F since u,v are distinct positive integers
below n. This yields a canonical candidate at excess uv−T≤e<J, a contradiction.
The same argument needs only S|(n+e)!, since a prime p dividing (n+e)!
must satisfy p≤n+e, and the exclusions of small prime powers continue to hold.
This is the stronger scalar statement chosen for the Lean proof.

**Consequences for P and P/S.** Write xᵢ=i+dᵢ, Σ dᵢ=e. Then
P/n! = ∏(1+dᵢ/i) ≥ 1+Σdᵢ/i ≥ 1+e/n by expanding with nonnegative
coefficients. Therefore P≥F(n+e)≥F(n+J). The rational function
(n+e)/(T+e) is nondecreasing in e: the cross-product difference relative to J
is (T−n)(e−J)≥0. Thus P/S≥F(n+J)/(T+J). All lower bounds are attained by
(1,…,n−1,n+J); the ratio is already an integer for every allowed tuple.

No mathematical gap found. Certification status of Lean is independent.

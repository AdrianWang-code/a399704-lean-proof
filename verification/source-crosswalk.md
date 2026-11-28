# Scope and source cross-check

The source checked was [Markus Sigg, OEIS A399704](https://oeis.org/A399704),
[tabulated values](https://oeis.org/A399704/list). The definition in the source
is a least final entry, not a sequence defined by already assuming the minimum
over all admissible tuples; distinguishing these avoids a circular proof.

- Original n≥3 → `3 ≤ n` in both final statements.
- Least k≥n with (n(n−1)/2+k) | (n−1)! k → `Candidate`,
  `baseSum_eq`, `term = Nat.find ...`, `term_spec`, `term_min`.
- (1,...,n−1,a(n)) → `canonical n (term n hn)`; `canonical_spec` certifies its
  cardinality, positivity, divisibility, and the two elementary value formulas.
- Distinct positive integer competitors → `v : Fin n → ℕ`,
  `Function.Injective v`, `∀ i, 0 < v i`; no presupposed sorting, upper bounds
  on the competitor or divisibility of an individual coordinate.
- Legal competitor / three objectives → `(∑ i, v i) ∣ ∏ i, v i`;
  conclusion is three weak lower bounds on sum, product and the quotient. The
  denominator is positive and divides the numerator, so Lean's natural
  division is equal to the exact rational quotient in the statement.
- The proof is about simultaneous minima, not their uniqueness or a closed form
  for the sequence terms.
- The November 2026 indexed OEIS text still calls this a conjecture. Targeted
  searches by the sequence ID, author, characteristic wording and English
  restatements returned no matching published proof in the results inspected.
  Related entries like [A063525](https://oeis.org/A063525) count certain triples
  and do not state these all-n minima. No historical priority claim follows.

See independent-verification.log alongside this file for the actual kernel and build.

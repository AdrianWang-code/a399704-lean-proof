import A399704

open scoped BigOperators

example {n : ℕ} (hn : 3 ≤ n) (v : Fin n → ℕ)
    (hdist : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hdiv : (∑ i, v i) ∣ (∏ i, v i)) :
    let c := A399704.canonical n (A399704.term n hn)
    A399704.total c ≤ ∑ i, v i ∧ A399704.product c ≤ ∏ i, v i ∧
      A399704.product c / A399704.total c ≤ (∏ i, v i) / (∑ i, v i) :=
  A399704.sigg_conjecture_tuple hn v hdist hpos hdiv

#print axioms A399704.sigg_conjecture
#print axioms A399704.sigg_conjecture_tuple
#print axioms A399704.FiniteCert.small_prime_free_certificate

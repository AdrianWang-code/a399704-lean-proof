import A399704.Reduction
import A399704.Small
import A399704.General

/-!
# The three minima conjecture for OEIS A399704

The natural-number quotient is exact for all valid inputs, since their
sum divides their product. Finsets represent unordered collections of
distinct positive integers; order is irrelevant to all three objectives.
-/
namespace A399704

open scoped BigOperators

theorem arithmetic_at {n : ℕ} (hn : 3 ≤ n) : ArithmeticAt n := by
  intro k hk h
  simp only [baseSum_eq] at h ⊢
  by_cases h80 : 80 ≤ n
  · exact general_min h80 hk h
  · exact FiniteCert.small_prime_free_certificate n k hn (by omega) hk h

/-- The least admissible canonical tail simultaneously minimizes the sum,
product, and exact product-to-sum quotient among all valid n-sets. -/
theorem sigg_conjecture {n : ℕ} (hn : 3 ≤ n) :
    let c := canonical n (term n hn)
    c.card = n ∧ Valid c ∧
      ∀ s : Finset ℕ, s.card = n → Valid s →
        total c ≤ total s ∧ product c ≤ product s ∧
          product c / total c ≤ product s / total s := by
  dsimp only
  obtain ⟨hc, hv, _, _⟩ := canonical_spec hn (term_spec n hn)
  exact ⟨hc, hv, fun s hs hvs => minima_of_arithmetic hn (arithmetic_at hn) s hs hvs⟩

/-- Direct tuple formulation equivalent to the OEIS statement. -/
theorem sigg_conjecture_tuple {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → ℕ) (hdist : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hdiv : (∑ i, v i) ∣ (∏ i, v i)) :
    let c := canonical n (term n hn)
    total c ≤ ∑ i, v i ∧ product c ≤ ∏ i, v i ∧
      product c / total c ≤ (∏ i, v i) / (∑ i, v i) :=
  tuple_minima_of_arithmetic hn (arithmetic_at hn) v hdist hpos hdiv

#print axioms sigg_conjecture
#print axioms sigg_conjecture_tuple
end A399704

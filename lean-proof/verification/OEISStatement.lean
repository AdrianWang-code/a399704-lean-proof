import A399704

/-! External statement check with no project definitions in the theorem statement.
The quotient is rational, so this also checks the interpretation of the natural
quotient in the main theorem. All coordinates are arbitrary with no ordering assumed. -/
namespace ExternalCheck

theorem oeis_A399704 (n : ℕ) (hn : 3 ≤ n) :
    ∃ a : ℕ, n ≤ a ∧ ((n-1)*n/2 + a) ∣ (n-1).factorial * a ∧
      (∀ b : ℕ, n ≤ b → ((n-1)*n/2 + b) ∣ (n-1).factorial * b → a ≤ b) ∧
      ∀ v : Fin n → ℕ, Function.Injective v → (∀ i, 0 < v i) →
        ((∑ i, v i) ∣ (∏ i, v i)) →
        ((n-1)*n/2 + a ≤ ∑ i, v i) ∧
        ((n-1).factorial * a ≤ ∏ i, v i) ∧
        (((n-1).factorial * a : ℕ) : ℚ) / (((n-1)*n/2 + a : ℕ) : ℚ)
          ≤ ((∏ i, v i : ℕ) : ℚ) / ((∑ i, v i : ℕ) : ℚ) := by
  let a := A399704.term n hn
  obtain ⟨ha, hd⟩ := A399704.term_spec n hn
  have hd' : ((n-1)*n/2 + a) ∣ (n-1).factorial * a := by
    simpa only [A399704.baseSum_eq] using hd
  refine ⟨a,ha,hd',?_,?_⟩
  · intro b hb he
    exact A399704.term_min n hn ⟨hb, by simpa only [A399704.baseSum_eq] using he⟩
  · intro v hv hp hdp
    have H := A399704.sigg_conjecture_tuple hn v hv hp hdp
    obtain ⟨_,_,hs,hp'⟩ := A399704.canonical_spec hn (A399704.term_spec n hn)
    simp only [hs,hp',A399704.baseSum_eq] at H
    obtain ⟨hs,hp'',hq⟩ := H
    refine ⟨hs,hp'',?_⟩
    rw [← Nat.cast_div_charZero hd', ← Nat.cast_div_charZero hdp]
    exact_mod_cast hq

#print axioms oeis_A399704
end ExternalCheck

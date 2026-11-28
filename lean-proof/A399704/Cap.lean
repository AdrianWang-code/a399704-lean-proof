import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

namespace A399704

private theorem three_factors {A B C N : ℕ}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hAN : A ≤ N) (hBN : B ≤ N) (hCN : C ≤ N) :
    A * B * C ∣ N.factorial := by
  have hs : ({A - 1, B - 1, C - 1} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    rcases hi with h | h | h <;> omega
  have ha : A - 1 ≠ B - 1 := by omega
  have hb : A - 1 ≠ C - 1 := by omega
  have hc : B - 1 ≠ C - 1 := by omega
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i + 1) hs
  rw [← Nat.factorial_eq_prod_range_add_one] at hh
  simpa [Finset.prod_insert, ha, hb, hc, show A - 1 + 1 = A by omega,
    show B - 1 + 1 = B by omega, show C - 1 + 1 = C by omega, mul_assoc] using hh

theorem even_cap {n : ℕ} (hn : 80 ≤ n) (he : Even n) :
    ∃ j : ℕ, 4*j ≤ n ∧ ((n-1)*n/2+n+j) ∣ (n-1).factorial * (n+j) := by
  obtain ⟨m, rfl⟩ := he
  have hm : 40 ≤ m := by omega
  have hex : ∃ u : ℕ, m < 2*(u+3)*(u+4) := by
    refine ⟨m, ?_⟩
    nlinarith [Nat.zero_le m]
  let u := Nat.find hex
  have hu_hi : m < 2*(u+3)*(u+4) := Nat.find_spec hex
  have hu_lo : 2*(u+3)*(u+2) ≤ m := by
    by_cases h : u = 0
    · simpa [h] using (show 12 ≤ m by omega)
    · obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero h
      have hf : ¬m < 2*(v+3)*(v+4) := Nat.find_min hex (show v < u by omega)
      rw [hv]
      convert le_of_not_gt hf using 1 <;> simp only [Nat.succ_eq_add_one] <;> ring
  let r := u+3
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hr2 : 2*r ≤ m := by
    change 2*(u+3) ≤ m
    nlinarith [Nat.zero_le u]
  let e := m - 2*(u+3)*(u+2)
  have heq : e + 2*(u+3)*(u+2) = m := by
    dsimp [e]
    omega
  have hecap : 4*e ≤ m+m := by nlinarith [Nat.zero_le u]
  let v := m+1-r
  have hv : v + r = m+1 := by dsimp [v]; omega
  have hmul : (m+m-1)*(m+m) = ((m+m-1)*m)*2 := by ring
  have hhalf : (m+m-1)*(m+m)/2 = (m+m-1)*m := by
    rw [hmul, Nat.mul_div_cancel _ (by decide)]
  have htri : (m+m-1)*m + m = (m+m)*m := by
    have h : m + m - 1 + 1 = m+m := by omega
    have hh := congrArg (fun a : ℕ => a*m) h
    simpa [Nat.add_mul] using hh
  have hfac : (m+m-1)*(m+m)/2+(m+m)+e = 2*(m+r)*v := by
    rw [hhalf]
    have hh := congrArg (fun a : ℕ => 2*(m+r)*a) hv
    rw [mul_add, mul_add] at hh
    dsimp [r] at hh ⊢
    nlinarith
  refine ⟨e, hecap, ?_⟩
  rw [hfac]
  have hd : 2*(m+r)*v ∣ (m+m-1).factorial :=
    three_factors (by omega) (by omega) (by omega) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  exact hd.trans (dvd_mul_right _ _)

theorem odd_cap {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    ((n-1)*n/2+n) ∣ (n-1).factorial * n := by
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by omega
  have hs : 2*m+1-1 = 2*m := by omega
  rw [hs]
  have hprod : 2*m*(2*m+1) = (m*(2*m+1))*2 := by ring
  rw [hprod, Nat.mul_div_cancel _ (by decide)]
  rw [show m*(2*m+1)+(2*m+1) = (m+1)*(2*m+1) by ring]
  exact Nat.mul_dvd_mul_right (Nat.dvd_factorial (by omega) (by omega)) (2*m+1)

#print axioms even_cap
#print axioms odd_cap
end A399704

import Mathlib.Data.Nat.Factorial.Basic
import Lean.Elab.Tactic.Omega

/-!
An exact kernel-decidable finite certificate for the small range of OEIS
A399704. It does not enumerate tuples and it does not use native_decide.

For a positive distinct n-set of sum n(n−1)/2+k, every entry is at most k;
its product then divides k!. Thus the last premise below is a necessary
condition for legality. No upper bound on k is assumed in the theorem.
-/
namespace A399704.FiniteCert

private def smallCandidate (n : ℕ) : ℕ :=
  match n with
  | 4 => 6 | 6 => 9 | 10 => 11 | 12 => 14 | 16 => 20 | 18 => 22
  | 22 => 24 | 28 => 30 | 30 => 33 | 36 => 37 | 40 => 45
  | 42 => 49 | 46 => 48 | 52 => 54 | 58 => 62 | 60 => 63
  | 66 => 69 | 70 => 76 | 72 => 76 | 78 => 79
  | _ => n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem candidateOK : ∀ i : Fin 80,
    i.val ≤ smallCandidate i.val ∧ smallCandidate i.val ≤ i.val + 7 ∧
    (3 ≤ i.val → (i.val - 1) * i.val / 2 + smallCandidate i.val ∣
      (i.val-1).factorial * smallCandidate i.val) := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem exclusionOK : ∀ (i : Fin 80) (e : Fin 8),
    e.val < smallCandidate i.val - i.val →
      ¬ ((i.val - 1) * i.val / 2 + (i.val + e.val) ∣
        (i.val + e.val).factorial) := by decide

theorem small_prime_free_certificate (n k : ℕ) (hn : 3 ≤ n) (h79 : n ≤ 79)
    (hnk : n ≤ k) (hdiv : (n - 1) * n / 2 + k ∣ k.factorial) :
    ∃ j, n ≤ j ∧ j ≤ k ∧ (n - 1) * n / 2 + j ∣ (n - 1).factorial * j := by
  have hc : n ≤ smallCandidate n ∧ smallCandidate n ≤ n + 7 ∧
      (3 ≤ n → (n - 1) * n / 2 + smallCandidate n ∣
        (n - 1).factorial * smallCandidate n) := candidateOK ⟨n, by omega⟩
  by_cases hck : smallCandidate n ≤ k
  · exact ⟨smallCandidate n, hc.1, hck, hc.2.2 hn⟩
  · have h7 := hc.2.1
    have he8 : k - n < 8 := by omega
    have he : k - n < smallCandidate n - n := by omega
    have heq : n + (k - n) = k := by omega
    have hd : k - n < smallCandidate n - n →
        ¬ ((n - 1) * n / 2 + (n + (k - n)) ∣
          (n + (k - n)).factorial) :=
      exclusionOK ⟨n, by omega⟩ ⟨k - n, he8⟩
    rw [heq] at hd
    exact False.elim (hd he hdiv)

#print axioms small_prime_free_certificate
end A399704.FiniteCert

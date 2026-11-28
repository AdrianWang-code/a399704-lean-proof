import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Definitions and general order-theoretic and arithmetic reductions for OEIS A399704.
A tuple of pairwise distinct positive integers is represented by its finite set of entries:
sum and product are independent of enumeration. -/
namespace A399704
open Finset

/-- The sum of the intended prefix 1, 2, ..., n-1 (also defined for n=0). -/
def baseSum (n : ℕ) : ℕ := ∑ i ∈ range n, i

@[simp] theorem baseSum_zero : baseSum 0 = 0 := by simp [baseSum]
@[simp] theorem baseSum_succ (n : ℕ) : baseSum (n+1) = baseSum n + n :=
  Finset.sum_range_succ _ _
theorem baseSum_eq (n : ℕ) : baseSum n = (n-1)*n/2 := by
  rw [baseSum, Finset.sum_range_id, Nat.mul_comm n (n-1)]

def total (s : Finset ℕ) := ∑ x ∈ s, x
def product (s : Finset ℕ) := ∏ x ∈ s, x
def Positive (s : Finset ℕ) : Prop := ∀ x ∈ s, 0 < x
def Valid (s : Finset ℕ) : Prop := Positive s ∧ total s ∣ product s

def Candidate (n k : ℕ) : Prop :=
  n ≤ k ∧ (baseSum n + k) ∣ (n-1).factorial * k

private theorem base_ge_self {n : ℕ} (hn : 3 ≤ n) : n ≤ baseSum n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 3 ≤ n
    · rw [baseSum_succ]; have := ih h; omega
    · have : n = 2 := by omega
      subst n; decide

theorem candidate_exists (n : ℕ) (hn : 3 ≤ n) : ∃ k, Candidate n k := by
  have hd : 2 ∣ (n-1).factorial := Nat.dvd_factorial (by decide) (by omega)
  refine ⟨baseSum n, base_ge_self hn, ?_⟩
  obtain ⟨d, hd⟩ := hd
  exact ⟨d, by rw [hd]; ring⟩

noncomputable def term (n : ℕ) (hn : 3 ≤ n) : ℕ := by
  classical exact Nat.find (candidate_exists n hn)

theorem term_spec (n : ℕ) (hn : 3 ≤ n) : Candidate n (term n hn) := by
  classical exact Nat.find_spec (candidate_exists n hn)

theorem term_min (n : ℕ) (hn : 3 ≤ n) {k : ℕ} (hk : Candidate n k) :
    term n hn ≤ k := by
  classical exact Nat.find_min' (candidate_exists n hn) hk

/-- The integers 1 to k, inclusive. -/
def initial (k : ℕ) := (range k).map ⟨Nat.succ, Nat.succ_injective⟩

@[simp] theorem mem_initial {x k : ℕ} : x ∈ initial k ↔ 0 < x ∧ x ≤ k := by
  cases x with
  | zero => simp [initial]
  | succ x => simp [initial, Nat.succ_le_iff]

@[simp] theorem initial_card (k : ℕ) : (initial k).card = k := by simp [initial]
@[simp] theorem initial_product (k : ℕ) : product (initial k) = k.factorial := by
  simp [product, initial, Nat.succ_eq_add_one, Finset.prod_range_add_one_eq_factorial]

private theorem initial_succ (k : ℕ) : initial (k+1) = insert (k+1) (initial k) := by
  ext x; simp; omega

@[simp] theorem initial_sum (k : ℕ) : total (initial k) = baseSum (k+1) := by
  induction k with
  | zero => simp [initial, total]
  | succ k ih =>
    have h : k+1 ∉ initial k := by simp
    rw [initial_succ, total, sum_insert h, ← total, ih, baseSum_succ (k+1), Nat.add_comm]

def canonical (n k : ℕ) := insert k (initial (n-1))

theorem canonical_spec {n k : ℕ} (hn : 3 ≤ n) (hk : Candidate n k) :
    (canonical n k).card = n ∧ Valid (canonical n k) ∧
    total (canonical n k) = baseSum n + k ∧
    product (canonical n k) = (n-1).factorial*k := by
  obtain ⟨hnk, hd⟩ := hk
  have hnot : k ∉ initial (n-1) := by simp; omega
  have hcard : (canonical n k).card = n := by simp [canonical, hnot]; omega
  have hp : Positive (canonical n k) := by
    intro x hx; rcases mem_insert.mp hx with rfl | h
    · omega
    · exact (mem_initial.mp h).1
  have hs : total (canonical n k) = baseSum n + k := by
    rw [canonical, total, sum_insert hnot, ← total, initial_sum, show n-1+1=n by omega, Nat.add_comm]
  have hprod : product (canonical n k) = (n-1).factorial*k := by
    rw [canonical, product, prod_insert hnot, ← product, initial_product, Nat.mul_comm]
  exact ⟨hcard, ⟨hp, by rwa [hs,hprod]⟩, hs, hprod⟩

end A399704

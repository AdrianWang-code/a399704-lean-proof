import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A399704

/-! The prime interpolation works solely with scalar inputs and exposes distinct
small factors instead of relying on an unverified enumeration. -/

theorem twice_tri_pred {n : ℕ} :
    2 * ((n-1)*n/2) = (n-1)*n := by
  apply Nat.two_mul_div_two_of_even
  simpa [mul_comm] using Nat.even_mul_pred_self n

theorem twice_base_sum {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n-1)*n/2+n) = n*(n+1) := by
  have h1 : (n-1)+1=n := by omega
  have h2 : ((n-1)+1)*n=n*n := congrArg (fun z : ℕ => z*n) h1
  nlinarith only [twice_tri_pred (n := n), h2]

/-- A prime dividing the competitor's sum but not `(n−1)!` and large enough to
survive factorial smoothness creates a product of two distinct numbers below n
in the interval from the triangular number through the original sum. -/
theorem prime_interpolation {n e p : ℕ} (hn : 80 ≤ n) (he : 4*e ≤ n)
    (hp : Nat.Prime p) (hnp : n < p) (hpn : p ≤ n+e)
    (hpd : p ∣ ((n-1)*n/2+n+e)) :
    ∃ u v : ℕ, 0 < u ∧ u < v ∧ v < n ∧
      (n-1)*n/2+n ≤ u*v ∧ u*v ≤ (n-1)*n/2+n+e := by
  obtain ⟨l, hl⟩ := hpd
  have hS : 2*(p*l) = n*(n+1)+2*e := by
    nlinarith only [hl, twice_base_sum (n := n) (by omega)]
  have hpl : 0<l := by
    by_contra! h
    have hl0 : l=0 := by omega
    simp [hl0] at hl
    omega
  obtain ⟨w, hw⟩ := hp.odd_of_ne_two (by omega)
  let u := w+1
  let v := 2*l-1
  have hu_eq : 2*u = p+1 := by dsimp [u]; omega
  have hv_eq : v+1 = 2*l := by dsimp [v]; omega
  have h_le : 2*l ≤ n := by
    by_contra! h
    have hx : (n+1)*(n+1) ≤ p*(2*l) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hS,hx,he]
  have h_lt : n < 2*l+e := by
    by_contra! h
    have hx : p*(2*l+e) ≤ p*n := Nat.mul_le_mul_left p h
    have hy : n*p ≤ n*(n+e) := Nat.mul_le_mul_left n hpn
    have hz : e*n ≤ e*p := Nat.mul_le_mul_left e (by omega)
    nlinarith only [hS,hx,hy,hz,hn]
  have huv : u < v := by omega
  have hbr : l ≤ u ∧ u ≤ l+e := by omega
  have hid : u*v + u = p*l+l := by
    have h₁ : (v+1)*u=(2*l)*u := congrArg (fun z : ℕ => z*u) hv_eq
    have h₂ : (2*u)*l=(p+1)*l := congrArg (fun z : ℕ => z*l) hu_eq
    nlinarith only [h₁,h₂]
  exact ⟨u,v,by omega,huv,by omega,by omega,by omega⟩

end A399704

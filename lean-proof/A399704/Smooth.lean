import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace A399704

/-- Two distinct positive members of [1,N] appear as different factors of N!. -/
theorem pair_dvd_factorial {a b N : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (haN : a ≤ N) (hbN : b ≤ N) : a*b ∣ N.factorial := by
  have hs : ({a,b} : Finset ℕ) ⊆ Finset.Ico 1 (N+1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Ico]
    rcases hx with rfl | rfl <;> omega
  have hd := Finset.prod_dvd_prod_of_subset _ _ id hs
  simpa [Finset.prod_Ico_id_eq_factorial, Finset.prod_insert, hab] using hd

/-- The power of two eventually dominates this explicitly shifted square. -/
private lemma sq_le_exp_aux (m : ℕ) : (m+8)^2 ≤ 2^(m+6) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have he : 2^(m+1+6) = (2:ℕ)^(m+6)*2 := by
      rw [show m+1+6 = (m+6)+1 by omega, pow_succ]
    change (m+1+8)^2 ≤ 2^(m+1+6)
    rw [he]
    calc
      (m+1+8)^2 ≤ 2 * (m+8)^2 := by nlinarith [Nat.zero_le (m*m)]
      _ ≤ 2^(m+6)*2 := by simpa [mul_comm] using (Nat.mul_le_mul_left 2 ih)

/-- Every prime power ≤ the relevant sum whose prime is < n/2 is present
in (n−1)!. The quotient q counts the multiples of p in [1,n−1]. -/
private lemma small_pow_dvd {n s p v : ℕ} (hn : 80 ≤ n) (hs : s < n^2) (hsp : 0 < s)
    (hp : p.Prime) (hpn : 2*p < n) (hd : p^v ∣ s) : p^v ∣ (n-1).factorial := by
  let q := (n-1)/p
  have hq2 : 2 ≤ q := (Nat.le_div_iff_mul_le hp.pos).2 (by omega)
  have hnq : n ≤ (q+1)*p := by
    have h := Nat.lt_mul_div_succ (n-1) hp.pos
    change n-1 < p*(q+1) at h
    rw [Nat.mul_comm] at h
    omega
  have hp2 : 2 ≤ p := hp.two_le
  have hshape : (q+1)^2 ≤ p^(q-1) := by
    by_cases h7 : 7 ≤ q
    · let u := q-7
      have ha : q+1 = u+8 := by dsimp [u]; omega
      have hb : q-1 = u+6 := by dsimp [u]; omega
      rw [ha, hb]
      exact (sq_le_exp_aux u).trans (Nat.pow_le_pow_left hp2 _)
    · have pq : (q+1)*p ≤ 7*p := Nat.mul_le_mul_right p (by omega)
      have h12 : 12 ≤ p := by omega
      by_cases h2 : q=2
      · simpa [h2] using (show 9 ≤ p by omega)
      · calc
          (q+1)^2 ≤ 7^2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ p^(q-1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hncover : n^2 ≤ p^(q+1) := by
    calc
      n^2 ≤ ((q+1)*p)^2 := Nat.pow_le_pow_left hnq 2
      _ = (q+1)^2*p^2 := mul_pow _ _ _
      _ ≤ p^(q-1)*p^2 := Nat.mul_le_mul_right _ hshape
      _ = p^(q+1) := by rw [← pow_add, show q-1+2 = q+1 by omega]
  have hvq : v ≤ q := by
    by_contra hv
    have h1 : p^(q+1) ≤ p^v := Nat.pow_le_pow_right hp.pos (by omega)
    have h2 := Nat.le_of_dvd hsp hd
    omega
  have hqp : p^q ∣ (p*q).factorial := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    omega
  have hqn : p*q ≤ n-1 := by
    exact Nat.mul_div_le (n-1) p
  exact ((pow_dvd_pow p hvq).trans hqp).trans (Nat.factorial_dvd_factorial hqn)

/-- Above the finite range, failure of canonical divisibility forces a large
prime factor. Legal tuples imply the stronger factorial premise on the left.
No primality or compositeness assumption about n+1 is needed. -/
theorem bad_prime {n e : ℕ} (hn : 80 ≤ n) (heven : Even n) (he : 4*e ≤ n)
    (hs : ((n-1)*n/2+n+e) ∣ (n+e).factorial)
    (hbad : ¬ ((n-1)*n/2+n+e) ∣ (n-1).factorial) :
    ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ∣ ((n-1)*n/2+n+e) := by
  let S := (n-1)*n/2+n+e
  change S ∣ (n+e).factorial at hs
  change ¬ S ∣ (n-1).factorial at hbad
  change ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ p ∣ S
  have hd2 : 2 ∣ (n-1)*n := dvd_mul_of_dvd_right (even_iff_two_dvd.mp heven) _
  have htw : 2*S = n*(n+1)+2*e := by
    have hdiv := Nat.div_mul_cancel hd2
    have hpred := congrArg (fun t : ℕ => t*n) (Nat.sub_add_cancel (show 1 ≤ n by omega))
    dsimp [S]
    nlinarith
  have hS : 0 < S := by dsimp [S]; omega
  have hSq : S < n^2 := by nlinarith
  have hSq2 : 2*S < (n+1)^2 := by nlinarith
  by_contra hno
  push_neg at hno
  apply hbad
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p v hp hpv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hpS := (dvd_pow_self p hv0).trans hpv
  have hpn : p < n := by
    by_contra h
    exact (hno p hp (by omega)) hpS
  by_cases hhalf : 2*p < n
  · exact small_pow_dvd hn hSq hS hp hhalf hpv
  by_cases hv1 : v = 1
  · simpa [hv1] using (Nat.dvd_factorial hp.pos (show p ≤ n-1 by omega))
  have hsquare : p^2 ∣ S := (pow_dvd_pow p (show 2 ≤ v by omega)).trans hpv
  have hh : n < 2*p := by
    by_contra hge
    have hmiddle : n = 2*p := by omega
    have hpr : 40 ≤ p := by omega
    have hb1 : p^2 * 2 < S := by nlinarith
    have hb2 : S < p^2 * (2+1) := by nlinarith [Nat.zero_le (p-40)]
    exact Nat.not_dvd_of_lt_of_lt_mul_succ hb1 hb2 hsquare
  have hs2 : S < 2*p^2 := by
    have hsq := Nat.pow_le_pow_left (show n+1 ≤ 2*p by omega) 2
    nlinarith
  have hSp : S = p^2 := Nat.eq_of_dvd_of_lt_two_mul hS.ne' hsquare hs2
  have hp2 := hp.two_le
  have hshort : n+e < 2*(p-1) := by
    by_contra hshort
    have hh': 3*p ≤ 2*n := by omega
    have hsq := Nat.pow_le_pow_left hh' 2
    nlinarith
  have hdivlt : (n+e)/(p-1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 hshort
  have hval := Nat.factorization_factorial_le_div_pred hp (n+e)
  have hval2 : 2 ≤ (n+e).factorial.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).1 (hsquare.trans hs)
  omega

#print axioms bad_prime
end A399704

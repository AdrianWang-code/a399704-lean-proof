import A399704.Base
namespace A399704
open Finset

/-- Universal bounds independent of divisibility. At fixed sum, the least possible
product is attained by concentrating all the excess over 1,...,n into the last entry. -/
theorem shape_bounds (s : Finset ℕ) (hp : Positive s) :
    baseSum (s.card+1) ≤ total s ∧
    (∀ x ∈ s, x ≤ total s - baseSum s.card) ∧
    (s.card-1).factorial * (total s - baseSum s.card) ≤ product s := by
  revert hp
  induction s using Finset.induction_on_max with
  | h0 => intro; simp [total, product]
  | step x s hx ih =>
    intro hpos
    have hx0 : 0 < x := hpos x (mem_insert_self _ _)
    have hs0 : Positive s := fun y hy => hpos y (mem_insert_of_mem hy)
    have hnot : x ∉ s := fun h => (Nat.lt_irrefl _) (hx _ h)
    have hznot : 0 ∉ s := fun h => (Nat.lt_irrefl _) (hs0 _ h)
    have hsub : insert 0 s ⊆ range x := by
      intro z hz; rcases mem_insert.mp hz with rfl | h
      · simpa using hx0
      · simpa using hx z h
    have hxcard : s.card + 1 ≤ x := by
      simpa [hznot] using card_le_card hsub
    obtain ⟨hs, _, hprod⟩ := ih hs0
    have hiSum : total (insert x s) = x + total s := by simp [total, hnot]
    have hiProd : product (insert x s) = x * product s := by simp [product, hnot]
    rw [card_insert_of_notMem hnot, hiSum, hiProd]
    refine ⟨?_, ?_, ?_⟩
    · rw [baseSum_succ (s.card+1)]; omega
    · intro y hy
      have hyx : y ≤ x := by rcases mem_insert.mp hy with rfl | h <;> first | rfl | exact (hx _ h).le
      omega
    · by_cases hn : s.card = 0
      · have he : s = ∅ := Finset.card_eq_zero.mp hn
        subst s; simp [total, product]
      · let n := s.card
        let e := total s - baseSum (n+1)
        have hn : 0 < n := by dsimp [n]; omega
        have hs' : baseSum n + n + e = total s := by
          dsimp [e,n]; rw [← baseSum_succ]; omega
        have hF : n.factorial = n*(n-1).factorial := by
          obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
          rw [hm, Nat.factorial_succ]; simp
        have heq₁ : total s - baseSum n = n+e := by omega
        have heq₂ : x+total s-baseSum (n+1) = x+e := by
          rw [baseSum_succ]; omega
        have hxn : n ≤ x := by dsimp [n]; omega
        have hc : n*(x+e) ≤ x*(n+e) := by
          nlinarith [Nat.mul_le_mul_right e hxn]
        change (n+1-1).factorial * (x+total s-baseSum (n+1)) ≤ x*product s
        rw [heq₂, show n+1-1=n by omega, hF]
        change (n-1).factorial * (total s-baseSum n) ≤ product s at hprod
        rw [heq₁] at hprod
        calc (n * (n-1).factorial)*(x+e) = (n-1).factorial*(n*(x+e)) := by ring
             _ ≤ (n-1).factorial*(x*(n+e)) := Nat.mul_le_mul_left _ hc
             _ = x*((n-1).factorial*(n+e)) := by ring
             _ ≤ x*product s := Nat.mul_le_mul_left _ hprod

/-- Pure arithmetic interface. No facts about the input tuple may be assumed here. -/
def ArithmeticAt (n : ℕ) :=
  ∀ k : ℕ, n ≤ k → (baseSum n+k) ∣ k.factorial →
    ∃ j, n ≤ j ∧ j ≤ k ∧ (baseSum n+j) ∣ (n-1).factorial*j

theorem minima_of_arithmetic {n : ℕ} (hn : 3 ≤ n) (ha : ArithmeticAt n)
    (s : Finset ℕ) (hc : s.card = n) (hv : Valid s) :
    let c := canonical n (term n hn)
    total c ≤ total s ∧ product c ≤ product s ∧
      product c / total c ≤ product s / total s := by
  dsimp only
  obtain ⟨_, hvc, hcs, hcp⟩ := canonical_spec hn (term_spec n hn)
  obtain ⟨hsp,hsd⟩ := hv
  obtain ⟨hs, hmax, hp⟩ := shape_bounds s hsp
  rw [hc] at hs hp hmax
  let k := total s - baseSum n
  have hk0 : n ≤ k := by rw [baseSum_succ] at hs; dsimp [k]; omega
  have hks : baseSum n+k = total s := by rw [baseSum_succ] at hs; dsimp [k]; omega
  have hsub : s ⊆ initial k := fun y hy => mem_initial.mpr ⟨hsp _ hy, hmax _ hy⟩
  have hpd : product s ∣ k.factorial := by
    rw [← initial_product k]; exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  obtain ⟨j, hjn, hjk, hjd⟩ := ha k hk0 (hks ▸ hsd.trans hpd)
  have ht := (term_min n hn ⟨hjn,hjd⟩).trans hjk
  have hsmin : total (canonical n (term n hn)) ≤ total s := by rw [hcs, ←hks]; omega
  have hpmin : product (canonical n (term n hn)) ≤ product s := by
    rw [hcp]; exact (Nat.mul_le_mul_left _ ht).trans hp
  refine ⟨hsmin,hpmin,?_⟩
  let f := (n-1).factorial
  let a := term n hn
  have hcross : (f*a)*(baseSum n+k) ≤ (f*k)*(baseSum n+a) := by
    nlinarith [Nat.mul_le_mul_left (f*baseSum n) ht]
  have hraw : product (canonical n (term n hn))*total s ≤ product s*total (canonical n (term n hn)) := by
    rw [hcp, hcs, ←hks]
    exact hcross.trans (Nat.mul_le_mul_right _ hp)
  have hx : 0 < total (canonical n (term n hn)) := by
    rw [hcs]; have hm := (term_spec n hn).1; omega
  have hy : 0 < total s := lt_of_lt_of_le hx hsmin
  let c := canonical n (term n hn)
  have hh : (product c / total c) * (total c * total s) ≤ (product s / total s) * (total c * total s) := by
    calc (product c / total c) * (total c * total s) = product c * total s := by
           rw [← Nat.mul_assoc, Nat.div_mul_cancel hvc.2]
         _ ≤ product s * total c := hraw
         _ = (product s / total s) * (total c * total s) := by
           rw [Nat.mul_comm (total c), ← Nat.mul_assoc, Nat.div_mul_cancel hsd]
  exact Nat.le_of_mul_le_mul_right hh (Nat.mul_pos hx hy)


/-- Literal ordered-tuple version: injectivity expresses pairwise distinctness. -/
theorem tuple_minima_of_arithmetic {n : ℕ} (hn : 3 ≤ n) (ha : ArithmeticAt n)
    (v : Fin n → ℕ) (hdist : Function.Injective v) (hpos : ∀ i, 0 < v i)
    (hdiv : (∑ i, v i) ∣ (∏ i, v i)) :
    let c := canonical n (term n hn)
    total c ≤ ∑ i, v i ∧ product c ≤ ∏ i, v i ∧
      product c / total c ≤ (∏ i, v i) / (∑ i, v i) := by
  let s := Finset.univ.map (⟨v, hdist⟩ : Fin n ↪ ℕ)
  have hcard : s.card = n := by simp [s]
  have hsum : total s = ∑ i, v i := by simp [s, total]
  have hprod : product s = ∏ i, v i := by simp [s, product]
  have hsp : Positive s := by
    intro z hz
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hz
    exact hi ▸ hpos i
  have hval : Valid s := ⟨hsp, by rwa [hsum, hprod]⟩
  simpa only [hsum, hprod] using minima_of_arithmetic hn ha s hcard hval

end A399704

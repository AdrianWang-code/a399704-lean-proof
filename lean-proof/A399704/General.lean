import A399704.Cap
import A399704.Smooth
import A399704.Interpolation

namespace A399704

/-- The strong arithmetic form of the general least-sum lemma; only divisibility
by k! is needed, because the product of distinct positive entries ≤k divides k!. -/
theorem general_min {n k : ℕ} (hn : 80 ≤ n) (hnk : n ≤ k)
    (hS : ((n-1)*n/2 + k) ∣ k.factorial) :
    ∃ j, n ≤ j ∧ j ≤ k ∧ ((n-1)*n/2+j) ∣ (n-1).factorial * j := by
  by_cases hE : Even n
  · obtain ⟨g,hg4,hg⟩ := even_cap hn hE
    let e := k-n
    have hke : k=n+e := by dsimp [e]; omega
    by_cases hge : g ≤ e
    · exact ⟨n+g, by omega, by omega, by simpa [Nat.add_assoc] using hg⟩
    have he : 4*e ≤ n := by omega
    have hs : ((n-1)*n/2+n+e) ∣ (n+e).factorial := by
      simpa [hke,Nat.add_assoc] using hS
    by_cases hF : ((n-1)*n/2+n+e) ∣ (n-1).factorial
    · refine ⟨k,hnk,le_rfl,?_⟩
      rw [hke]
      simpa [Nat.add_assoc] using hF.trans (dvd_mul_right (n-1).factorial (n+e))
    obtain ⟨p,hp,hpn,hpd⟩ := bad_prime hn hE he hs hF
    have hpn' : n < p := by
      by_contra! h
      have hEq : n=p := by omega
      have hEven : Even p := hEq ▸ hE
      have := hp.even_iff.mp hEven
      omega
    have hpk : p ≤ n+e := hp.dvd_factorial.mp (hpd.trans hs)
    obtain ⟨u,v,hu,huv,hv,hlo,hhi⟩ :=
      prime_interpolation hn he hp hpn' hpk hpd
    have ht : u*v ∣ (n-1).factorial :=
      pair_dvd_factorial hu (by omega) (by omega) (by omega) (by omega)
    let j := u*v - ((n-1)*n/2)
    have hrec : (n-1)*n/2+j = u*v := by dsimp [j]; omega
    refine ⟨j,by omega,by omega,?_⟩
    rw [hrec]
    exact ht.trans (dvd_mul_right _ _)
  · exact ⟨n, le_rfl, hnk, odd_cap (by omega) (Nat.not_even_iff_odd.mp hE)⟩

#print axioms general_min

end A399704

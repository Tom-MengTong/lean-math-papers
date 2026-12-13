import PrimeGaps07998.PrimeOrder

/-! Existence of the first descending prime prefix by descent. The unit tail is retained for small products. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {X r s a b q n m z : ℕ}

theorem min_increase (hr : r ≠ 1) (hf : Squarefree r) (ha : r / r.minFac ≠ 1) :
    r.minFac < (r / r.minFac).minFac := by
  have hp := Nat.minFac_prime hr
  have hq := Nat.minFac_prime ha
  have hu := Nat.minFac_dvd (r / r.minFac)
  have he : r.minFac * (r / r.minFac) = r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have h₁ := Nat.minFac_le_of_dvd (n:=r) hq.two_le (hu.trans (show r/r.minFac ∣ r from ⟨_,(Nat.div_mul_cancel (Nat.minFac_dvd r)).symm⟩))
  apply lt_of_le_of_ne h₁
  intro hh
  have hc := Nat.coprime_of_squarefree_mul (show Squarefree (r.minFac*(r/r.minFac))
    by rw [he];exact hf)
  rw [← hh] at hu
  exact hp.coprime_iff_not_dvd.mp hc hu

theorem Separated.step (h : Separated r s) (hs : 0 < s) (hr : r ≠ 1)
    (hf : Squarefree r) (ha : r / r.minFac ≠ 1) :
    Separated (r / r.minFac) (r.minFac*s) := by
  have hh := min_increase hr hf ha
  have hp := Nat.minFac_prime hr
  refine (maxPrime_le (Nat.minFac_pos _)).mpr fun k hk => ?_
  rw [Nat.primeFactors_mul hp.ne_zero hs.ne',hp.primeFactors] at hk
  rcases mem_union.mp hk with hi|hi
  · exact (mem_singleton.mp hi).trans_lt hh
  · exact ((maxPrime_le (Nat.minFac_pos _)).mp h _ hi).trans hh

theorem first_descent (hX : 1 ≤ X) (hs : 0 < s) (hr : X < r) (hf : Squarefree r)
    (ho : Separated r s) : ∃ a b, r*s = a*b ∧ First X a b := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    rcases le_or_gt (r/r.minFac) X with hl|hl
    · exact ⟨r,s,rfl,hl,by rw [capPrime,ite_eq_left hr];exact ho⟩
    have hp := Nat.minFac_prime (show r ≠ 1 by omega)
    have he := Nat.div_mul_cancel (Nat.minFac_dvd r)
    have ha := hf.squarefree_of_dvd (show r/r.minFac ∣ r from ⟨_,he.symm⟩)
    obtain ⟨a,b,hab,h'⟩ := ih (r/r.minFac) (Nat.div_lt_self (by omega) hp.one_lt)
      (Nat.mul_pos hp.pos hs) hl ha (ho.step hs (by omega) hf (by omega))
    exact ⟨a,b,by rwa [← mul_assoc,he] at hab,h'⟩

theorem first_exists (hX : 1 ≤ X) (hf : Squarefree q) :
    ∃ r s, q = r*s ∧ First X r s := by
  rcases le_or_gt q X with hl|hl
  · exact ⟨q,1,(mul_one q).symm,(Nat.div_le_self ..).trans hl,
      by simp [maxPrime_one,capPrime,hl.not_gt]⟩
  · simpa only [mul_one] using first_descent hX zero_lt_one hl hf
      (by rw [Separated,maxPrime_one];exact Nat.minFac_pos _)

end PrimeGaps.HB

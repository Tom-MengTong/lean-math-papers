import PrimeGaps07998.TagRectangle

/-! A strict ordering of two prime supports is a comparison of separate integer labels. It already enforces their coprimality. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {X r s a b q n m z : ℕ}

def maxPrime (n : ℕ) := n.primeFactors.sup id
def capPrime (X r : ℕ) := if X < r then r.minFac else 1

def Separated (r s : ℕ) := maxPrime s < r.minFac
def First (X r s : ℕ) := r / r.minFac ≤ X ∧ maxPrime s < capPrime X r

theorem maxPrime_one : maxPrime 1 = 0 := by simp [maxPrime]

theorem maxPrime_le (hz : 0 < z) :
    maxPrime n < z ↔ ∀ p ∈ n.primeFactors, p < z := Finset.sup_lt_iff hz

theorem maxPrime_small (hs : 0 < s) (hu : maxPrime s < 1) : s = 1 := by
  by_contra hh
  have hl := (maxPrime_le (by decide : 0 < 1)).mp hu s.minFac
    ((Nat.minFac_prime hh).mem_primeFactors (Nat.minFac_dvd _) hs.ne')
  exact hl.not_ge (Nat.minFac_pos s)

theorem First.separated (h : First X r s) : Separated r s := by
  refine h.2.trans_le ?_
  unfold capPrime
  split
  · exact le_rfl
  exact Nat.minFac_pos _

theorem First.small (h : First X r s) (hr : r ≤ X) (hs : 0 < s) : s = 1 := by
  apply maxPrime_small hs
  simpa only [capPrime,hr.not_gt,↓reduceIte] using h.2

theorem Separated.coprime (u : Separated r s) (hs : 0 < s) (hr : r.minFac ≤ a.minFac) :
    a.Coprime s := by
  refine Nat.coprime_of_dvd fun k hk ha hks => ?_
  have hi := (maxPrime_le (Nat.minFac_pos _)).mp u k (hk.mem_primeFactors hks hs.ne')
  exact hi.not_ge (hr.trans (Nat.minFac_le_of_dvd hk.two_le ha))

theorem First.coprime (u : First X r s) (hs : 0 < s) : r.Coprime s :=
  u.separated.coprime hs le_rfl

theorem First.dvd (u : First X r s) (hs : 0 < s) (he : r*s=a*b)
    (hr : r.minFac ≤ a.minFac) : a ∣ r :=
  (u.separated.coprime hs hr).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right a b)

theorem First.force (h : First X r s) (g : First X a b) (hr : 0 < r) (hs : 0 < s)
    (hb : 0 < b) (he : r*s=a*b) (hu : r.minFac ≤ a.minFac) : r = a := by
  have hd := h.dvd hs he hu
  rcases hu.eq_or_lt with heq | hlt
  · exact Nat.dvd_antisymm (g.dvd hb he.symm heq.ge) hd
  by_cases hh : r ≤ X
  · have hb' := g.small ((Nat.le_of_dvd hr hd).trans hh) hb
    rw [h.small hh hs,hb',mul_one,mul_one] at he
    exact he
  have hz : 1 ≤ X := (Nat.div_pos (Nat.minFac_le hr) (Nat.minFac_pos r)).trans_le h.1
  have hp := Nat.minFac_prime (show r ≠ 1 by omega)
  have hc : a.Coprime r.minFac := (hp.coprime_iff_not_dvd.mpr
    (fun hv => hlt.not_ge (Nat.minFac_le_of_dvd hp.two_le hv))).symm
  have hu' : a ∣ r / r.minFac := by
    apply hc.dvd_of_dvd_mul_right
    rw [Nat.div_mul_cancel (Nat.minFac_dvd _)]
    exact hd
  have hl : a ≤ X := (Nat.le_of_dvd (Nat.div_pos (Nat.minFac_le hr)
    (Nat.minFac_pos _)) hu').trans h.1
  rw [g.small hl hb,mul_one] at he
  exact False.elim (hh ((Nat.le_mul_of_pos_right r hs).trans (he.trans_le hl)))

theorem First.unique (h : First X r s) (g : First X a b) (hr : 0 < r) (hs : 0 < s)
    (ha : 0 < a) (hb : 0 < b) (he : r*s=a*b) : r = a ∧ s = b := by
  have hu : r = a := (le_total r.minFac a.minFac).elim
    (h.force g hr hs hb he) (fun e => (g.force h ha hb hs he.symm e).symm)
  subst a
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr he⟩

end PrimeGaps.HB

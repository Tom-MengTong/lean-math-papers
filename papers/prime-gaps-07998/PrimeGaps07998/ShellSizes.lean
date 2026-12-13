import PrimeGaps07998.FirstCut
import PrimeGaps07998.PlainTags

/-! The true smooth shell and integer scales for its first descending prime prefix. The prefix and its complement each fit the 17/100 bound. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction.Moebius
variable {L c C y z : ℝ} {r s a b q n m l : ℕ}

def smallCap (L : ℝ) := cutoff L (1/25)
def axis (L : ℝ) := cutoff L (17/100)
def ceiling (L : ℝ) := cutoff L H
def ground (L : ℝ) := cutoff L (1/5)
def light (L : ℝ) (n : ℕ) := ∀ t ∈ n.primeFactors, t ≤ axis L

theorem light_mul (ha : 0 < a) (hb : 0 < b) :
    light L (a*b) ↔ light L a ∧ light L b := by
  simp only [light,Nat.primeFactors_mul ha.ne' hb.ne',mem_union,or_imp,forall_and]

theorem in_shell (hl : 0 < L) (hn : 0 < n) :
    n ∈ shellSet (ceiling L) L ↔ n ∈ Ioc (ground L) (ceiling L) ∧ light L n := by
  have he : light L n ↔ ∀ p ∈ n.primeFactors, scale L p ≤ 17/100 :=
    forall_congr' fun _ => forall_congr' fun h =>
      le_cutoff hl (Nat.mem_primeFactors.mp h).1.pos
  have hb : n ∈ Ioc (ground L) (ceiling L) ↔ 0 < n ∧ 1/5 < scale L n ∧ scale L n ≤ H :=
    mem_band hl
  rw [shellSet,mem_filter,mem_Icc,hb,he,ceiling,le_cutoff hl hn]
  exact ⟨fun h => ⟨⟨hn,h.2.1,h.1.2⟩,h.2.2.2⟩,fun h =>
    ⟨⟨hn,h.1.2.2⟩,h.1.2.1,h.1.2.2,h.2⟩⟩

theorem axis_size (hr : r ≤ axis L) : (r:ℝ) ≤ p L 0.17 := by
  rw [show (0.17:ℝ) = 17/100 by norm_num]
  exact (Nat.cast_le.mpr hr).trans (Nat.floor_le (pos _ _).le)

theorem cap_square (hl : 0 ≤ L) : smallCap L * smallCap L ≤ axis L := by
  have hs : (smallCap L:ℝ) ≤ p L (1/25) := Nat.floor_le (pos _ _).le
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine (mul_le_mul hs hs (by positivity) (pos _ _).le).trans ?_
  rw [pmul]
  exact pmono hl (by norm_num)

theorem First.left (h : First (smallCap L) r s) (hl : 0 ≤ L)
    (hr : 0 < r) (ha : light L r) : r ≤ axis L := by
  let u := r/r.minFac
  have he : u*r.minFac = r := Nat.div_mul_cancel (Nat.minFac_dvd _)
  by_cases hm : r = 1
  · rw [hm];exact cutoff_pos hl (by norm_num)
  have hp := Nat.minFac_prime hm
  by_cases hu : u = 1
  · have he' : r = r.minFac := by simpa only [hu,one_mul] using he.symm
    exact he'.trans_le (ha _ (hp.mem_primeFactors (Nat.minFac_dvd _) hr.ne'))
  have hu' : 0 < u := Nat.div_pos (Nat.minFac_le hr) (Nat.minFac_pos _)
  have ht : r.minFac ≤ u := Nat.minFac_le_of_dvd (by omega) ⟨_,he.symm⟩
  exact he.symm.trans_le ((Nat.mul_le_mul h.1 (ht.trans h.1)).trans (cap_square hl))

theorem First.right (h : First (smallCap L) r s) (hl : 0 ≤ L)
    (hs : 0 < s) (ha : r*s ≤ ceiling L) : s ≤ axis L := by
  rcases le_or_gt r (smallCap L) with hr|hr
  · rw [h.small hr hs];exact cutoff_pos hl (by norm_num)
  by_contra hh
  have h₁ : p L (1/25) < r := (Nat.floor_lt (pos _ _).le).mp hr
  have h₂ : p L (17/100) < s := (Nat.floor_lt (pos _ _).le).mp (lt_of_not_ge hh)
  have h₃ : (r:ℝ)*s ≤ p L H := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (pos _ _).le)
  have h₄ := mul_lt_mul_of_pos_right h₁ (pos L (17/100))
  rw [pmul] at h₄
  exact h₄.not_ge ((mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg _)).trans
    (h₃.trans (pmono hl (by norm_num [H]))))

end PrimeGaps.HB

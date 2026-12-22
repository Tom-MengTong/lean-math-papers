import QRound
/-! Rational frequencies for the two independent finite Fourier
expansions. Nearest-integer representatives keep circular spacing. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
variable {l R : ℕ} [NeZero l] [NeZero R]

def posZ {m : ℕ} (v : ZMod m) := (v.val:ℝ) / m

def freq (v : ZMod R) (c : ZMod l) := posZ v - posZ c

lemma int_spacing {x L : ℝ} (hL : 0 < L) {j : ℤ} (hj : (j:ℝ) = x*L) (hn : j ≠ 0) :
    1/L ≤ |x| := by
  rw [div_le_iff₀ hL,← abs_of_pos hL,←abs_mul,←hj]
  exact_mod_cast Int.one_le_abs hn

omit [NeZero R] in
lemma freq_spacing (v : ZMod R) : Apart univ (fun c : ZMod l => remZ (freq v c)) (1/l) := by
  intro c _ d _ h
  let a := round (freq v c)
  let b := round (freq v d)
  have hl : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos _
  have hj : ((d.val - (c.val:ℤ) + (b-a)*l : ℤ):ℝ) =
      (remZ (freq v c) - remZ (freq v d))*l := by
    push_cast
    change _ = ((posZ v - posZ c - a) - (posZ v - posZ d - b))*l
    simp only [posZ]; field_simp; ring
  refine int_spacing hl hj ?_
  intro he
  have he' := congrArg (fun u : ℤ => (u:ZMod l)) he
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_self,ZMod.natCast_zmod_val,mul_zero,add_zero,Int.cast_zero] at he'
  exact h (sub_eq_zero.mp he').symm

lemma rem_eq_zero (v : ZMod R) (c : ZMod l) :
    remZ (freq v c) = 0 ↔ freq v c = 0 := by
  constructor
  · intro h
    have ha : ∀ {m : ℕ} [NeZero m] (u : ZMod m), 0 ≤ posZ u ∧ posZ u < 1 := by
      intro m hm u
      refine ⟨by unfold posZ; positivity,?_⟩
      rw [posZ,div_lt_one (by exact_mod_cast NeZero.pos m : 0 < (m:ℝ))]
      exact_mod_cast u.val_lt
    have he : freq v c = round (freq v c) := sub_eq_zero.mp h
    have hlo : (-1:ℝ) < (round (freq v c):ℝ) := by rw [←he,freq]; linarith [(ha c).2,(ha v).1]
    have hhi : (round (freq v c):ℝ) < 1 := by rw [←he,freq]; linarith [(ha v).2,(ha c).1]
    have hn : -1 < round (freq v c) := by exact_mod_cast hlo
    have hp : round (freq v c) < 1 := by exact_mod_cast hhi
    rw [he,show round (freq v c) = 0 by omega,Int.cast_zero]
  · intro h; simp [remZ,h]

lemma freq_nonzero (v : ZMod R) (c : ZMod l) (h : freq v c ≠ 0) :
    1 / ((R:ℝ)*l) ≤ |remZ (freq v c)| := by
  have hl : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos _
  have hr : 0 < (R:ℝ) := by exact_mod_cast NeZero.pos _
  let a := round (freq v c)
  have hj : (((v.val:ℤ)*l - (c.val:ℤ)*R - a*R*l:ℤ):ℝ) =
      remZ (freq v c)*((R:ℝ)*l) := by
    push_cast
    change _ = (posZ v - posZ c - a)*((R:ℝ)*l)
    simp only [posZ]; field_simp
  apply int_spacing (by positivity) hj
  intro he
  rw [he,Int.cast_zero] at hj
  exact h ((rem_eq_zero v c).mp ((mul_eq_zero.mp hj.symm).resolve_right (by positivity)))

#print axioms freq_spacing
#print axioms freq_nonzero
end
end FourSelmer.Arc

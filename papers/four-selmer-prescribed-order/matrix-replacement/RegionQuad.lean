import RegionInside

/-! The same wide radius fits a joint pair. One height-dependent
bound works simultaneously for all coefficients and the right side. -/
open Finset Real FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {X F : ℝ} {h j A B U V : ℕ} {l k : ℤ}
  {d : Local A U} {d' : Local B V}

def coefficient (h : ℕ) := ⌊cap h 321⌋₊
def joint (X F : ℝ) (h : ℕ) (l k : ℤ) (hl : l ≠ 0)
    (x : Primitive d) (y : Primitive d') :=
  (surface A B l k hl x.pos y.pos (wide X F h) (coefficient h)).quad

namespace Range
variable (r : Range X F h j)
include r
lemma coeff_le : coefficient h ≤ wide X F h := by
  have hs : 2*√X ≤ (wide X F h:ℝ) := r.rad_lower (cap_ge_one h (by norm_num))
  exact Nat.cast_le.mp ((Nat.floor_le (cap_pos _ _).le).trans (r.high.trans
    (by linarith [sqrt_nonneg X])) : (coefficient h:ℝ) ≤ (wide X F h:ℝ))

lemma radius : (wide X F h:ℝ) ≤ X := by
  have m := (cap_mono h (show (81:ℝ) ≤ 321 by norm_num)).trans r.high
  exact r.rad_le.trans ((mul_le_mul_of_nonneg_right m (sqrt_nonneg X)).trans_eq
    (mul_self_sqrt (zero_le_one.trans r.hx)))

lemma quad_bounds (hl : l ≠ 0) (k : ℤ) (x : Primitive d) (y : Primitive d') :
    (joint X F h l k hl x y).Bounds X h :=
  ⟨Nat.floor_le (cap_pos h 321).le,r.rad_le,r.base,
    (log_le_log (show 0 < 2*(wide X F h:ℝ) by
      have he := r.base; positivity)
      (mul_le_mul_of_nonneg_left r.radius (by norm_num))).trans r.logBound⟩

lemma coeff_mul {m : ℕ} (hm : (m:ℝ) ≤ F)
    (ha : (A:ℝ) ≤ cap h 160) (hb : (B:ℝ) ≤ cap h 160) :
    4*m*A*B ≤ coefficient h := by
  apply Nat.le_floor
  push_cast
  have ht := r.tiny
  have hf := r.hf
  have hc := cap_pos h 1
  have hg := cap_pos h 160
  calc
    _ ≤ cap h 1 * cap h 160 * cap h 160 :=
      mul_le_mul (mul_le_mul (by linarith : 4*(m:ℝ) ≤ cap h 1) ha (by positivity) hc.le)
        hb (by positivity) (by positivity)
    _ = _ := by rw [cap_mul,cap_mul]; norm_num

lemma size (hl : l ≠ 0) (hk : k ≠ 0) (hlb : (l.natAbs:ℝ) ≤ F)
    (hkb : (k.natAbs:ℝ) ≤ F*X) (ha : (A:ℝ) ≤ cap h 160) (hb : (B:ℝ) ≤ cap h 160)
    (x : Primitive d) (y : Primitive d') :
    (joint X F h l k hl x y).Size := by
  have hp := Nat.pos_of_ne_zero d.freeA.ne_zero
  have hp' := Nat.pos_of_ne_zero d'.freeA.ne_zero
  have hx := x.pos
  have hy := y.pos
  have h1 := Int.natAbs_pos.mpr hl
  have h2 := Int.natAbs_pos.mpr hk
  have z := x.zb.le
  have t := y.zb.le
  have hm : A*(l.natAbs*y.z^2) ≤ coefficient h := by
    refine le_trans (Nat.mul_le_mul_left A (Nat.mul_le_mul_left _ t)) ?_
    exact (by nlinarith [Nat.zero_le (l.natAbs*A*B)] :
      A*(l.natAbs*(2*B)) ≤ 4*l.natAbs*A*B).trans (r.coeff_mul hlb ha hb)
  have hn : B*x.z^2 ≤ coefficient h := by
    refine le_trans (Nat.mul_le_mul_left B z) ?_
    exact (by nlinarith : B*(2*A) ≤ 4*1*A*B).trans
      (r.coeff_mul (m:=1) (by simpa using r.hf) ha hb)
  have hr : k.natAbs*x.z^2*y.z^2 ≤ wide X F h ^ 4 := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ z) t).trans ?_
    rw [show k.natAbs*(2*A)*(2*B)=4*k.natAbs*A*B by ring]
    have hF : 4*F*A*B ≤ cap h 321 := by
      have ht := r.tiny
      have hf := r.hf
      have hc := cap_pos h 1
      have hg := cap_pos h 160
      calc
        _ ≤ cap h 1 * cap h 160 * cap h 160 :=
          mul_le_mul (mul_le_mul (by linarith : 4*F ≤ cap h 1) ha (by positivity) hc.le)
            hb (by positivity) (by positivity)
        _ = _ := by rw [cap_mul,cap_mul]; norm_num
    have ht : √X ≤ (wide X F h:ℝ) := by
      have hh : 2*√X ≤ (wide X F h:ℝ) := r.rad_lower (cap_ge_one h (by norm_num))
      linarith [sqrt_nonneg X]
    have hc : 1 ≤ (wide X F h:ℝ) :=
      Nat.one_le_cast.mpr (le_trans (by decide : 1 ≤ 2) r.base)
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast
    calc
      _ ≤ 4*(F*X)*A*B := by gcongr
      _ = (4*F*A*B)*X := by ring
      _ ≤ (wide X F h:ℝ) * (wide X F h:ℝ)^2 :=
        mul_le_mul (hF.trans (r.high.trans ht))
          ((Real.sq_sqrt (zero_le_one.trans r.hx)).symm.le.trans (by gcongr))
          (zero_le_one.trans r.hx) (by positivity)
      _ = (wide X F h:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hc (by decide)
  refine ⟨r.base,r.coeff_le,?_,?_,?_,?_,?_⟩ <;>
    simp only [joint,surface,Dual.quad,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow,
      Int.natAbs_natCast]
  · exact ⟨by apply Nat.succ_le_of_lt; positivity,(Nat.le_mul_of_pos_left _ hp).trans hm⟩
  · exact ⟨by apply Nat.succ_le_of_lt; positivity,(Nat.le_mul_of_pos_left _ hp').trans hn⟩
  · exact ⟨by apply Nat.succ_le_of_lt; positivity,hm⟩
  · exact ⟨by apply Nat.succ_le_of_lt; positivity,hn⟩
  · exact ⟨by positivity,hr⟩

#print axioms size
end Range
end
end FourSelmer.NormGrid

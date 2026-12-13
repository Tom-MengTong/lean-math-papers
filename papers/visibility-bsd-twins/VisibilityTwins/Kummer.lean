module

public import VisibilityTwins.Curves
public import VisibilityTwins.Descent

@[expose] public section

/-! Square-class values on mathlib points. This file links both special points
and the open chart to the homogeneous model. The cohomological identification
with an isogeny Selmer group is not used or asserted here. -/
namespace VisibilityTwins
open WeierstrassCurve

namespace Kummer
variable {k : Type*} [Field k] {a b d : k}

open scoped Classical in
/-- A representative of the usual x-coordinate square class. -/
noncomputable def value : (C a b).Point → k
  | .zero => 1
  | .some x _ _ => if x = 0 then b else x

def Realized (a b d : k) : Prop :=
  ∃ P : (C a b).Point, ∃ t : k, t ≠ 0 ∧ value P = d*t^2

def Cover (a b d : k) : Prop :=
  ∃ m n w : k, (m ≠ 0 ∨ n ≠ 0) ∧ d*w^2 = d^2*m^4 + a*d*m^2*n^2 + b*n^4

theorem cover_iff (hs : (C a b).Δ ≠ 0) (hd : d ≠ 0) :
    Cover a b d ↔ Realized a b d := by
  classical
  have hb : b ≠ 0 := by
    intro h
    simp [disc,h] at hs
  constructor
  · rintro ⟨m,n,w,h,he⟩
    by_cases hn : n = 0
    · subst n
      have hm := h.resolve_right (by simp)
      have ew : w^2 = d*m^4 := mul_left_cancel₀ hd (by linear_combination he)
      have hw : w ≠ 0 := by
        intro hw
        have h' := mul_ne_zero hd (pow_ne_zero 4 hm)
        exact h' (by rw [← ew,hw]; simp)
      refine ⟨.zero, m^2/w, div_ne_zero (pow_ne_zero 2 hm) hw, ?_⟩
      simp only [value]
      field_simp
      linear_combination ew
    by_cases hm : m = 0
    · subst m
      have hw : w ≠ 0 := by
        intro hw
        simp [hw,hb,hn] at he
      have h₀ : (C a b).Nonsingular 0 0 :=
        (Affine.equation_iff_nonsingular_of_Δ_ne_zero hs).mp (by rw [equation]; simp)
      refine ⟨.some 0 0 h₀,w/n^2,div_ne_zero hw (pow_ne_zero 2 hn),?_⟩
      simp only [value, ite_true]
      field_simp
      linear_combination -he
    · let x := d*(m/n)^2
      let y := d*m*w/n^3
      have hx : x ≠ 0 := mul_ne_zero hd (pow_ne_zero _ (div_ne_zero hm hn))
      have hp : (C a b).Nonsingular x y := by
        rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hs, equation]
        dsimp [x,y]
        field_simp
        linear_combination he
      exact ⟨.some x y hp,m/n,div_ne_zero hm hn,by simp only [value,ite_eq_right hx]; rfl⟩
  · rintro ⟨P,t,ht,hval⟩
    cases P with
    | zero =>
      change 1 = d*t^2 at hval
      exact ⟨t,0,t,Or.inl ht,by simp only [zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 4 ≠ 0), mul_zero, add_zero]; linear_combination d*t^2*hval⟩
    | some x y hp =>
      by_cases hx : x = 0
      · simp [value,hx] at hval
        exact ⟨0,1,t,Or.inr one_ne_zero,by simp [hval]⟩
      simp only [value, ite_eq_right hx] at hval
      have hy := (equation ..).mp hp.1
      rw [hval] at hy
      refine ⟨t,1,y/(d*t),Or.inr one_ne_zero,?_⟩
      field_simp
      linear_combination hy

end Kummer

namespace Input
variable (i : Input)

def At (k : Type*) [Field k] (d : ℤ) : Prop :=
  Kummer.Realized (-50700*(i.D:k)) (632736000*(i.D:k)^2) (d:k)

lemma at_iff (k : Type*) [Field k] [CharZero k] {d : ℤ} (hd : d ≠ 0) :
    i.At k d ↔ Quartic.Soluble k d (390*i.D) := by
  have hh : (i.D : k) ≠ 0 := by exact_mod_cast i.D_pos.ne'
  have hdk : (d:k) ≠ 0 := by exact_mod_cast hd
  rw [At, ← Kummer.cover_iff (twin_smooth hh) hdk]
  unfold Kummer.Cover Quartic.Soluble
  push_cast
  simp_rw [Quartic.form_eq]
  refine exists_congr fun m => exists_congr fun n => exists_congr fun w => and_congr_right fun _ => ?_
  ring_nf

/-- Exactly the squarefree integers represented by the pointwise Kummer values
over the reals and at every finite prime. -/
theorem local_images_iff (d : ℤ) (hs : Squarefree d) :
    (i.At ℝ d ∧ ∀ (p : ℕ) [Fact p.Prime], i.At ℚ_[p] d) ↔ d = 1 ∨ d = 65 := by
  simp_rw [i.at_iff _ hs.ne_zero]
  exact i.descent_iff d hs

end Input
end VisibilityTwins

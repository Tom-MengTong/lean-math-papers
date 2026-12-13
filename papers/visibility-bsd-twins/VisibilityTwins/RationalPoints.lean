module

public import VisibilityTwins.Rank
public import VisibilityTwins.Models

@[expose] public section

/-! Exact rational point groups on both curves. -/
namespace VisibilityTwins
open WeierstrassCurve Affine
open Affine.Point (some add_self_of_Y_ne some_ne_zero)

namespace Growth

def nonzeroX {a b : ℚ} : (C a b).Point → Prop
  | .zero => False
  | .some x _ _ => x ≠ 0

noncomputable def pointSize (M : Model) (i : Input) {a b : ℚ} :
    (C a b).Point → ℝ
  | .zero => 0
  | .some x _ _ => size M i x

lemma doubleX {a b x y : ℚ} (h : (C a b).Nonsingular x y) (hy : y ≠ 0) :
    (C a b).addX x x ((C a b).slope x x y y) = ((x^2-b)/(2*y))^2 := by
  have hn : y ≠ (C a b).negY x y := by
    rw [negY_eq]
    intro e
    apply hy
    linear_combination e/2
  rw [addX,slope_of_Y_ne rfl hn,negY_eq]
  simp only [C,zero_mul,add_zero,sub_zero,sub_neg_eq_add,← two_mul]
  field_simp
  linear_combination -4*(a+2*x)*(equation ..).mp h.1

lemma double_strict (M : Model) (i : Input)
    (hb : ¬IsSquare (M.b*(i.D:ℚ)^2))
    (hc : ¬IsSquare ((M.a*(i.D:ℚ))^2-4*(M.b*(i.D:ℚ)^2)))
    (P : (C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).Point) (hp : nonzeroX P) :
    nonzeroX (P+P) ∧ pointSize M i P < pointSize M i (P+P) := by
  cases P with
  | zero => exact False.elim hp
  | some x y h =>
    change x ≠ 0 at hp
    have hy : y ≠ 0 := by
      intro e
      have he := (equation ..).mp h.1
      rw [e,zero_pow (by decide : 2 ≠ 0)] at he
      have hx := (mul_eq_zero.mp he.symm).resolve_left hp
      apply hc
      refine ⟨2*x+M.a*(i.D:ℚ),?_⟩
      linear_combination -4*hx
    have hn : y ≠ (C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).negY x y := by
      rw [negY_eq]
      intro e
      apply hy
      linear_combination e/2
    have hxb : x^2-M.b*(i.D:ℚ)^2 ≠ 0 := by
      intro e
      exact hb ⟨x,by rw [← sq,sub_eq_zero.mp e]⟩
    rw [add_self_of_Y_ne hn,nonzeroX,pointSize,pointSize,doubleX h hy]
    exact ⟨pow_ne_zero 2 (div_ne_zero hxb (mul_ne_zero two_ne_zero hy)),
      grows_on_model M i hy h.1⟩

/-- A maximum of the 2-adic x-norm would be contradicted by doubling. -/
lemma no_other (M : Model) (i : Input)
    (hf : Finite (C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).Point)
    (hb : ¬IsSquare (M.b*(i.D:ℚ)^2))
    (hc : ¬IsSquare ((M.a*(i.D:ℚ))^2-4*(M.b*(i.D:ℚ)^2)))
    (P : (C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).Point) : ¬ nonzeroX P := by
  intro he
  let S := {Q : (C (M.a*(i.D:ℚ)) (M.b*(i.D:ℚ)^2)).Point // nonzeroX Q}
  have : Nonempty S := ⟨⟨P,he⟩⟩
  obtain ⟨R,hm⟩ := Finite.exists_max (fun Q : S => pointSize M i Q.val)
  obtain ⟨hd,hg⟩ := double_strict M i hb hc R.val R.property
  exact (not_lt_of_ge (hm ⟨R.val+R.val,hd⟩)) hg

lemma not_65 {r : ℚ} (h : r ≠ 0) : ¬IsSquare (65*r^2) := by
  intro hs
  have ht : IsSquare (65:ℚ) := by simpa [h] using hs.div (IsSquare.sq r)
  have hn : IsSquare (65:ℕ) := Rat.isSquare_natCast_iff.mp (by simpa using ht)
  obtain ⟨n,he⟩ := hn
  have : (65:ZMod 3) = (n:ZMod 3)*n := by exact_mod_cast
    (congrArg (fun j : ℕ => (j : ZMod 3)) he)
  have hh : ∀ v : ZMod 3, (65:ZMod 3) ≠ v*v := by decide
  exact hh _ this

lemma two_points {a b : ℚ} (hd : (C a b).Δ ≠ 0)
    (h : ∀ P : (C a b).Point, ¬ nonzeroX P) :
    Nat.card (C a b).Point = 2 := by
  have h₀ : (C a b).Nonsingular 0 0 :=
    (equation_iff_nonsingular_of_Δ_ne_zero hd).mp (by rw [equation]; simp)
  let f : Bool → (C a b).Point := fun t => if t then some 0 0 h₀ else 0
  have hi : Function.Injective f := by
    rintro (_|_) (_|_) <;> simp [f,some_ne_zero,Ne.symm (some_ne_zero h₀)]
  have hs : Function.Surjective f := by
    rintro (_|⟨x,y,g⟩)
    · exact ⟨false,rfl⟩
    · have hx : x = 0 := not_not.mp (h (some x y g))
      have hy : y = 0 := by simpa [hx] using (equation ..).mp g.1
      subst x y
      exact ⟨true,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  simp

end Growth

open Growth

theorem Input.rational_card (i : Input) :
    Nat.card (E (i.D:ℚ)).Point = 2 ∧ Nat.card (Twin (i.D:ℚ)).Point = 2 := by
  have hd : (i.D:ℚ) ≠ 0 := by exact_mod_cast i.D_pos.ne'
  have hn (n : ℚ) (hn : n ≠ 0) := not_65 (mul_ne_zero hn hd)
  obtain ⟨he,ht⟩ := i.rational_points_finite
  constructor
  · apply two_points (E_smooth hd)
    have hs := no_other left i
    simp only [left,Int.cast_ofNat] at hs
    apply hs he
    · convert hn 195 (by norm_num) using 2; ring
    · convert hn 3120 (by norm_num) using 2; ring
  · apply two_points (twin_smooth hd)
    have hs := no_other right i
    simp only [right,Int.cast_neg,Int.cast_ofNat] at hs
    apply hs ht
    · convert hn 3120 (by norm_num) using 2; ring
    · convert hn 780 (by norm_num) using 2; ring

end VisibilityTwins

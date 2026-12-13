module

public import VisibilityTwins.Kummer

@[expose] public section

/-! A point of infinite order from two square-class exclusions. -/
namespace VisibilityTwins
open WeierstrassCurve Affine
open Affine.Point (some add_of_X_ne add_self_of_Y_eq add_self_of_Y_ne some_ne_zero)

namespace Kummer

lemma infinite_criterion {G : Type*} [AddCommGroup G] {P T : G}
    (htwo : ∀ R : G, R+R = 0 → R = 0 ∨ R = T)
    (ht : ∀ R : G, T ≠ R+R) (hp : ∀ R : G, P ≠ R+R)
    (hs : ∀ R : G, P+T ≠ R+R) : ¬ IsOfFinAddOrder P := by
  intro h
  have hn := addOrderOf_pos_iff.mpr h
  have hz := addOrderOf_nsmul_eq_zero P
  rcases Nat.even_or_odd (addOrderOf P) with ⟨m,hm⟩|⟨m,hm⟩
  · rw [hm,add_smul] at hz
    rcases htwo _ hz with e|e
    · have := addOrderOf_le_of_nsmul_eq_zero (show 0 < m by omega) e
      omega
    · rcases Nat.even_or_odd m with ⟨l,hl⟩|⟨l,hl⟩
      · apply ht (l • P)
        rw [← e,hl,add_smul]
      · apply hs (P + l • P)
        rw [← e,hl,add_smul,mul_smul,two_smul,one_smul]
        abel
  · apply hp (P+m • P)
    rw [hm,add_smul,mul_smul,two_smul,one_smul] at hz
    calc
      P = P + 0 := (add_zero _).symm
      _ = _ := by rw [← hz]; abel

variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] {a b x y : k}

lemma double_sq (hb : ¬IsSquare b) (R : (C a b).Point) :
    IsSquare (value (R+R)) := by
  cases R with
  | zero => exact IsSquare.one
  | some x y h =>
    by_cases hy : y = (C a b).negY x y
    · rw [add_self_of_Y_eq hy]
      exact IsSquare.one
    have hy0 : y ≠ 0 := fun e => hy (by rw [negY_eq,e,neg_zero])
    have hxb : x^2-b ≠ 0 := sub_ne_zero.mpr (fun e => hb ⟨x, by rw [← sq,e]⟩)
    have ex : (C a b).addX x x ((C a b).slope x x y y) = ((x^2-b)/(2*y))^2 := by
      rw [addX,slope_of_Y_ne rfl hy,negY_eq]
      simp only [C,zero_mul,add_zero,sub_zero,sub_neg_eq_add,← two_mul]
      field_simp
      have eq := (equation ..).mp h.1
      linear_combination -4*(a+2*x)*eq
    have en := pow_ne_zero 2 (div_ne_zero hxb (mul_ne_zero two_ne_zero hy0))
    rw [add_self_of_Y_ne hy,value,ex,ite_eq_right en]
    exact IsSquare.sq _

omit [CharZero k] in
lemma translate (h : (C a b).Nonsingular x y) (h₀ : (C a b).Nonsingular 0 0)
    (hx : x ≠ 0) (hb : b ≠ 0) :
    value (some x y h + some 0 0 h₀) = b/x := by
  have ex : (C a b).addX x 0 ((C a b).slope x 0 y 0) = b/x := by
    rw [addX,slope_of_X_ne hx]
    simp only [C,zero_mul,add_zero,sub_zero]
    field_simp
    linear_combination (equation ..).mp h.1
  rw [add_of_X_ne hx,value,ex,ite_eq_right (div_ne_zero hb hx)]

lemma point_infinite (h : (C a b).Nonsingular x y) (hx : x ≠ 0)
    (hb : ¬IsSquare b) (hx' : ¬IsSquare x) (hbx : ¬IsSquare (b/x))
    (hn : ∀ t : k, t^2+a*t+b ≠ 0) :
    ¬IsOfFinAddOrder (some x y h) := by
  have hb' : b ≠ 0 := fun e => hb (e ▸ IsSquare.zero)
  have h₀ : (C a b).Nonsingular 0 0 := by
    rw [nonsingular_iff',equation]
    exact ⟨by simp,Or.inl (by simpa [C] using hb')⟩
  refine infinite_criterion (T:=some 0 0 h₀) ?_ ?_ ?_ ?_
  · rintro (_|⟨u,v,g⟩) hg
    · exact Or.inl rfl
    have hv : v = (C a b).negY u v := by
      by_contra hv
      rw [add_self_of_Y_ne hv] at hg
      exact some_ne_zero _ hg
    rw [negY_eq] at hv
    have hv0 : v = 0 := by linear_combination hv / 2
    have eu := (equation ..).mp g.1
    rw [hv0,zero_pow (by decide : 2 ≠ 0)] at eu
    exact Or.inr ((some.injEq ..).mpr ⟨(mul_eq_zero.mp eu.symm).resolve_right (hn u), hv0⟩)
  · intro R he
    have := double_sq hb R
    rw [← he,value,ite_eq_left rfl] at this
    exact hb this
  · intro R he
    have := double_sq hb R
    rw [← he,value,ite_eq_right hx] at this
    exact hx' this
  · intro R he
    apply hbx
    rw [← translate h h₀ hx hb',he]
    exact double_sq hb R

end Kummer
end VisibilityTwins

module

public import VisibilityTwins.DualDescent

@[expose] public section

/-! From local square classes to a dichotomy on every rational point. -/
namespace VisibilityTwins
open WeierstrassCurve Affine

/-- On the open chart either x or its translate by (0,0) is a square. -/
def TwoClasses {K : Type*} [Field K] (a b : K) :=
  ∀ x y : K, x ≠ 0 → (C a b).Equation x y → IsSquare x ∨ IsSquare (b/x)

lemma representative {x : ℚ} (hx : x ≠ 0) :
    ∃ d : ℤ, Squarefree d ∧ ∃ t : ℚ, t ≠ 0 ∧ x = d*t^2 := by
  obtain ⟨e,d,he,hs⟩ := exists_sq_mul_squarefree (x.num*(x.den:ℤ))
  have hn : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have h₀ : e ≠ 0 := by
    intro h0
    have hm := mul_ne_zero (Rat.num_ne_zero.mpr hx) (show (x.den:ℤ) ≠ 0 by exact_mod_cast x.den_ne_zero)
    exact hm (by rw [← he,h0]; simp)
  refine ⟨d,hs,e/(x.den:ℚ),div_ne_zero (by exact_mod_cast h₀) hn,?_⟩
  have hq : (e:ℚ)^2*d = (x.num:ℚ)*x.den := by exact_mod_cast he
  calc
    x = (x.num:ℚ)/x.den := (Rat.num_div_den x).symm
    _ = _ := by field_simp; linear_combination -hq

lemma realize_over {a b d : ℤ} {x y t : ℚ} (h : (C (a:ℚ) (b:ℚ)).Equation x y)
    (hx : x ≠ 0) (ht : t ≠ 0) (he : x = d*t^2)
    (K : Type*) [Field K] [CharZero K] (hs : (C (a:K) (b:K)).Δ ≠ 0) :
    Kummer.Realized (a:K) (b:K) (d:K) := by
  have hh : (C (a:K) (b:K)).Equation x y := by
    rw [equation] at h ⊢
    exact_mod_cast h
  have hn : (x:K) ≠ 0 := by exact_mod_cast hx
  refine ⟨.some x y ((equation_iff_nonsingular_of_Δ_ne_zero hs).mp hh),t,
    by exact_mod_cast ht,?_⟩
  rw [Kummer.value,ite_eq_right hn]
  exact_mod_cast he

lemma rational_classes {a b : ℤ} {w : ℚ} (hb : (b:ℚ) = 65*w^2)
    (hs : ∀ (K : Type) [Field K] [CharZero K], (C (a:K) (b:K)).Δ ≠ 0)
    (test : ∀ d : ℤ, Squarefree d →
      (Kummer.Realized (a:ℝ) (b:ℝ) (d:ℝ) ∧
      ∀ (p : ℕ) [Fact p.Prime], Kummer.Realized (a:ℚ_[p]) (b:ℚ_[p]) (d:ℚ_[p])) →
      d = 1 ∨ d = 65) : TwoClasses (a:ℚ) (b:ℚ) := by
  intro x y hx h
  obtain ⟨d,hd,t,ht,he⟩ := representative hx
  rcases test d hd ⟨realize_over h hx ht he ℝ (hs ℝ),
    fun p _ => realize_over h hx ht he ℚ_[p] (hs ℚ_[p])⟩ with e|e
  · left
    rw [he,e,Int.cast_one,one_mul]
    exact IsSquare.sq _
  · right
    rw [hb,he,e]
    convert IsSquare.sq (w/t) using 1
    norm_num
    field_simp

namespace Input
variable (i : Input)

theorem E_classes : TwoClasses (25350*(i.D:ℚ)) (2471625*(i.D:ℚ)^2) := by
  have h : TwoClasses ((25350*i.D:ℤ):ℚ) ((2471625*i.D^2:ℤ):ℚ) := by
    apply rational_classes (w:=195*(i.D:ℚ)) (by push_cast; ring)
    · intro k _ _
      push_cast
      exact E_smooth (show (i.D:k) ≠ 0 by exact_mod_cast i.D_pos.ne')
    · intro d hs h
      push_cast at h
      exact (i.dual_images_iff d hs).mp h
  push_cast at h
  exact h

theorem twin_classes : TwoClasses (-50700*(i.D:ℚ)) (632736000*(i.D:ℚ)^2) := by
  have h : TwoClasses ((-50700*i.D:ℤ):ℚ) ((632736000*i.D^2:ℤ):ℚ) := by
    apply rational_classes (w:=3120*(i.D:ℚ)) (by push_cast; ring)
    · intro k _ _
      push_cast
      exact twin_smooth (show (i.D:k) ≠ 0 by exact_mod_cast i.D_pos.ne')
    · intro d hs h
      push_cast at h
      exact (i.local_images_iff d hs).mp h
  push_cast at h
  exact h

end Input
end VisibilityTwins

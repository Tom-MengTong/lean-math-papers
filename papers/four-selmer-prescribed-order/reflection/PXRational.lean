import PXRoot
import NXFamily

/-! A choice of rational axes using the least real root. No assumption
about an integral or a minimal equation. -/
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
namespace FourSelmer.Signed

def cubic (X : WeierstrassCurve ℚ) (x : ℚ) : ℚ :=
  x^3 + X.a₂*x^2 + X.a₄*x + X.a₆

variable {X : WeierstrassCurve ℚ}

lemma divided {x y : ℚ} (a : cubic X x = 0) (b : cubic X y = 0) (n : x ≠ y) :
    x^2+x*y+y^2 + X.a₂*(x+y) + X.a₄ = 0 := by
  unfold cubic at a b
  apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2 + X.a₂*(x+y) + X.a₄) = 0 from
    by linear_combination a-b)).resolve_left
  exact sub_ne_zero.mpr n

theorem three {x y z : ℚ} (A1 : X.a₁ = 0) (A3 : X.a₃ = 0)
    (a : cubic X x = 0) (b : cubic X y = 0) (c : cubic X z = 0)
    (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) :
    Roots X x (y-x) (z-x) := by
  have v := divided a b i
  have w := divided a c j
  have h : x+y+z+X.a₂ = 0 := by
    refine (mul_eq_zero.mp (show (y-z)*(x+y+z+X.a₂) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr k)
    linear_combination v-w
  have g : X.a₄ = x*y+x*z+y*z := by linear_combination v - (x+y)*h
  unfold cubic at a
  refine ⟨A1,?_,A3,?_,?_,sub_ne_zero.mpr (Ne.symm i),
    sub_ne_zero.mpr (Ne.symm j),fun e => k (sub_left_inj.mp e)⟩
  · linear_combination h
  · linear_combination g
  · linear_combination a - x^2*h - x*g

theorem minimum (A1 : X.a₁ = 0) (A3 : X.a₃ = 0)
    {x y z : ℚ} (a : cubic X x = 0) (b : cubic X y = 0) (c : cubic X z = 0)
    (i : x ≠ y) (j : x ≠ z) (k : y ≠ z) :
    ∃ e s t, Roots X e s t ∧ 0 < s ∧ 0 < t := by
  rcases lt_or_gt_of_ne i with u|u
  · rcases lt_or_gt_of_ne j with v|v
    · exact ⟨_,_,_,three A1 A3 a b c i j k, sub_pos.mpr u,sub_pos.mpr v⟩
    exact ⟨_,_,_,three A1 A3 c a b j.symm k.symm i,sub_pos.mpr v,sub_pos.mpr (v.trans u)⟩
  rcases lt_or_gt_of_ne k with v|v
  · exact ⟨_,_,_,three A1 A3 b a c i.symm k j,sub_pos.mpr u,sub_pos.mpr v⟩
  exact ⟨_,_,_,three A1 A3 c b a k.symm j.symm i.symm,sub_pos.mpr v,sub_pos.mpr (v.trans u)⟩

theorem nontrivial_root (A1 : X.a₁ = 0) (A3 : X.a₃ = 0)
    (P : X.toAffine.Point) (h : (2:ℕ) • P = 0) (n : P ≠ 0) :
    ∃ x, cubic X x = 0 ∧ ∃ u : X.toAffine.Nonsingular x 0, P = .some x 0 u := by
  have e := eq_neg_of_add_eq_zero_left ((two_nsmul P).symm.trans h)
  rcases P with _|⟨x,y,u⟩
  · exact (n rfl).elim
  rw [Point.neg_some,Point.some.injEq] at e
  have d := e.2
  simp only [negY,toAffine,A1,A3,zero_mul] at d
  have : y = 0 := by linarith
  subst y
  refine ⟨x,?_,u,rfl⟩
  simpa [cubic] using ((equation_iff x 0).mp u.1).symm

theorem root_exists (A1 : X.a₁ = 0) (A3 : X.a₃ = 0)
    (h : Nat.card {P : X.toAffine.Point | (2:ℕ) • P = 0} = 4) :
    ∃ e s t, Roots X e s t ∧ 0 < s ∧ 0 < t := by
  classical
  let T := {P : X.toAffine.Point | (2:ℕ) • P = 0}
  let _ : Finite T := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
  let _ : Fintype T := Fintype.ofFinite T
  let O : T := ⟨0,by change (2:ℕ) • (0 : X.toAffine.Point) = 0; simp⟩
  let f : T ≃ Fin 4 := Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact h)
  let g := (Equiv.swap 0 (f O)).trans f.symm
  have b : g 0 = O := by simp [g]
  have i : Function.Injective (fun a => (g a).val) := Subtype.val_injective.comp g.injective
  have n (a : Fin 4) (w : a ≠ 0) : (g a).val ≠ 0 := by
    intro j
    exact w (i (show (g a).val = (g 0).val by rw [b];exact j))
  obtain ⟨x,hx,u,r⟩ := nontrivial_root A1 A3 (g 1).val (g 1).property (n 1 (by decide))
  obtain ⟨y,hy,v,s⟩ := nontrivial_root A1 A3 (g 2).val (g 2).property (n 2 (by decide))
  obtain ⟨z,hz,w,t⟩ := nontrivial_root A1 A3 (g 3).val (g 3).property (n 3 (by decide))
  apply minimum A1 A3 hx hy hz
  · intro k; subst y; exact (by decide : (1:Fin 4) ≠ 2) (i (r.trans s.symm))
  · intro k; subst z; exact (by decide : (1:Fin 4) ≠ 3) (i (r.trans t.symm))
  intro k; subst z; exact (by decide : (2:Fin 4) ≠ 3) (i (s.trans t.symm))

#print axioms root_exists
end FourSelmer.Signed

import QGauss
/-! Complete numerator sum with an inverse twist. The crude bound on
the complementary modulus costs D² once, even at prime powers. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m D : ℕ} [NeZero m] {G : Rect}

def pair (r : ZMod m) (a : (ZMod m)ˣ) (h c : ℤ × ℤ) :=
  atom r a h.1 c.1 * atom r a h.2 c.2

def fourGauss (r : ZMod m) (a : (ZMod m)ˣ) (G : Rect) (c : Pt) :=
  pair r a (co G).1 c.1 * pair r a (co G).2 c.2

def entry (r : ZMod m) (a : (ZMod m)ˣ) (G : Rect) (c : Pt) (u : ℤ) :=
  ZMod.stdAddChar (r * (-(G.b:ZMod m)*(a:ZMod m) + (u:ZMod m)*(↑a⁻¹:ZMod m))) * fourGauss r a G c

def bulk (r : ZMod m) (G : Rect) (c : Pt) (u : ℤ) :=
  ∑ a : (ZMod m)ˣ, entry r a G c u

lemma pair_le {r : ZMod m} (hr : IsUnit r) (a : (ZMod m)ˣ) {h : ℤ × ℤ}
    (h₁ : coeff h.1 D) (h₂ : coeff h.2 D) (c : ℤ × ℤ) :
    ‖pair r a h c‖ ≤ 2 * (D:ℝ) * m := by
  rw [pair,norm_mul]
  apply (mul_le_mul (atom_le hr a h₁ _) (atom_le hr a h₂ _) (norm_nonneg _) (sqrt_nonneg _)).trans
  exact (Real.mul_self_sqrt (by positivity)).le

lemma crude {r : ZMod m} (hr : IsUnit r) (h : G.Size) (c : Pt) (u : ℤ) :
    ‖bulk r G c u‖ ≤ 4 * (G.D:ℝ)^2 * m^3 := by
  have hcard : Fintype.card (ZMod m)ˣ ≤ m := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective
      (fun a : (ZMod m)ˣ => (a:ZMod m)) Units.val_injective
  have hs (a : (ZMod m)ˣ) (_ : a ∈ univ) :
      ‖entry r a G c u‖ ≤ (2 * (G.D:ℝ) * m)^2 := by
    rw [entry,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,fourGauss,norm_mul,sq]
    have ha : coeff (co G).1.2 G.D := by simpa [co,coeff] using h.a
    have hb : coeff (co G).2.2 G.D := by simpa [co,coeff] using h.b
    exact mul_le_mul (pair_le (h:=(co G).1) hr a h.c ha _) (pair_le (h:=(co G).2) hr a h.d hb _)
      (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum hs).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans
  exact le_of_eq (by ring)

#print axioms crude
end
end FourSelmer.Arc.Residue

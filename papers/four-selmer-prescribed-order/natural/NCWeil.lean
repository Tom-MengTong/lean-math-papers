import NCReal
import NBActual
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.WeilPairing.Basic

/-! A real conjugation cannot act as a scalar on E[4].
Bilinearity would make every value of the Weil pairing two-torsion. -/
open TauCeti WeierstrassCurve FourSelmer.Favored FourSelmer.Twist
noncomputable section
namespace FourSelmer.RealPlace
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

lemma exists_point (h : Good W) : ∃ x : W.TorsionCoeff 4, (2:ℕ) • x ≠ 0 := by
  have n : ¬ Subsingleton (two W.PointCoeff) := by
    intro s
    have a := Nat.card_eq_one_iff_unique.mpr ⟨s,inferInstance⟩
    rw [(points W h).size] at a
    contradiction
  have : Nontrivial (two W.PointCoeff) := not_subsingleton_iff_nontrivial.mp n
  obtain ⟨y,t⟩ := exists_ne (0 : two W.PointCoeff)
  obtain ⟨x,d⟩ := (points W h).half y.val
  have f : (4:ℕ) • x = 0 := by
    rw [show (4:ℕ)=2*2 by rfl,mul_smul,d]
    exact two_iff.mp y.property
  refine ⟨⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr f⟩,fun e => ?_⟩
  exact t (Subtype.ext (d.symm.trans (congrArg Subtype.val e)))

theorem nonscalar (h : Good W) {σ : AbsoluteGaloisGroup ℚ}
    (r : ∀ z : KummerCoeff ℚ 4, σ • z + z = 0) :
    ¬ ((∀ x : W.TorsionCoeff 4, σ • x = x) ∨
      (∀ x : W.TorsionCoeff 4, σ • x = -x)) := by
  intro g
  let w := W.torsionCoeffWeilPairing 4 (Tower.unit ℚ 4)
  obtain ⟨x,hx⟩ := exists_point W h
  apply hx
  apply W.torsionCoeffWeilPairing_nondegenerate 4 (Tower.unit ℚ 4)
  intro y
  have a : w (σ • x) (σ • y) = w x y := by
    rcases g with t|t
    · rw [t,t]
    rw [t,t,map_neg w,AddMonoidHom.neg_apply,map_neg,neg_neg]
  have e : σ • w x y = w x y :=
    (W.torsionCoeffWeilPairing_smul 4 (Tower.unit ℚ 4) σ x y).symm.trans a
  have b := r (w x y)
  rw [e] at b
  change w ((2:ℕ) • x) y = 0
  rw [two_nsmul,map_add,AddMonoidHom.add_apply]
  exact b

#print axioms nonscalar
end FourSelmer.RealPlace

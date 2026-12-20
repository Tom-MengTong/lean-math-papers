module

public import CasselsArithmetic.DeltaEvaluate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable [CharZero K] [X.IsElliptic]
theorem fixed_tame (s : G) (neg : ∀ z : X.TorsionCoeff 4, s • z = -z)
    (index : (nsmulAddMonoidHom (α := X.toAffine.Point) 2).range.index =
      Nat.card (AddSubgroup.torsionBy X.toAffine.Point 2))
    (x : C) (hx : H1pi _ _ x ∈ (X.kummerMap 2 (two_unit K)).range) :
    ∀ g : G, g • x.val s = x.val s := by
  obtain ⟨w,u⟩ := rational_exhaust s neg index x hx
  obtain ⟨P,q⟩ := quarter (X.baseTorsionCoeff 2 w)
  obtain ⟨z,r⟩ := tame_input P (by
    intro g
    rw [q,show g • inc X (up X (X.baseTorsionCoeff 2 w)) =
      inc X (up X (g • X.baseTorsionCoeff 2 w)) from rfl,X.smul_baseTorsionCoeff])
  have eq := (same_tame s neg ((project_class w q r).trans u)).symm.trans (tame_at s neg q r)
  intro g
  rw [eq,X.smul_baseTorsionCoeff]

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ} [W.IsElliptic]
local notation "R" => ℚ_[p]
local notation "A" => (W⁄ℚ_[p])

/-- A representative of the actual relative class, evaluated on the
ordered pair (g,s) and its reverse. This does not equate evaluation
of a cochain with the invariant map. -/
theorem symbol {B D : WeierstrassCurve R} [B.IsElliptic] [D.IsElliptic]
    {i : Mark A B} {j : Mark A D} (I : Eight i) (J : Eight j)
    (hp : ¬ p ∣ 2) (s : AbsoluteGaloisGroup R) (hs : s ∈ inert R)
    (neg : ∀ z : (A).TorsionCoeff 4, s • z = -z)
    (agree : ∀ g ∈ inert R, I.action g = J.action g)
    (x y : Z1 (AbsoluteGaloisGroup R) ((A).TorsionCoeff 2))
    (hx : H1pi _ _ x ∈ ((A).kummerMap 2 (two_unit R)).range)
    (hy : H1pi _ _ y ∈ ((A).kummerMap 2 (two_unit R)).range)
    (u : point i y) (v : point j y) {c : Br R} (e : Value i j x y c) :
    ∃ γ : Z2 (AbsoluteGaloisGroup R) (UnitsCoeff R),
      unitsRepH2Equiv R (H2pi _ _ γ) = c ∧
      ∀ g, γ.val (g,s) = weil (defect I J g (x.val s)) (y.val s) ∧ γ.val (s,g) = 0 := by
  obtain ⟨d,a,b,t⟩ := local_value I J hp s neg agree x y hx u v e
  obtain ⟨γ,r,l⟩ := cup d y
  refine ⟨γ,r.trans t.symm,fun g => ?_⟩
  rw [l,l,a g,b s hs,fixed_tame s neg (padic_index W p hp) y hy]
  simp [weil]

end Delta
end
end CasselsRelations.Arith

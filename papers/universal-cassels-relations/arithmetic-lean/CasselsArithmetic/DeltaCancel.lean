module

public import CasselsArithmetic.DeltaLift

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
variable {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}

variable [CharZero K] [X.IsElliptic] [Y.IsElliptic] [Z.IsElliptic]
    (f : Raised x) (y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)) (κ : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K → UnitsCoeff K) (m : Mark X Y) (n : Mark X Z)

/-- Inhomogeneous differential. The correction need not be a cocycle. -/
def corrects : Prop := Continuous κ ∧ ∀ g h k : G,
  g • κ (h,k) - κ (g*h,k) + κ (g,h*k) - κ (g,h) =
    weil (m.two (boundary f g h)) ((g*h) • m.two (y.val k))

theorem common : corrects f y κ m ↔ corrects f y κ n := by
  simp only [corrects,← map_smul m.two,← map_smul n.two,m.weil_eq,n.weil_eq]

/-- The local representative with the restriction of a common correction.
It uses the curve's own ordinary Weil pairing. -/
def corrected (a : Lift x) (γ : Z2 G U) : Prop :=
  a.onCurve m ∧ ∀ g h : G,
    γ.val (g,h) = weil (m.two (residual a f g)) (g • m.two (y.val h)) - κ (g,h)

theorem subtract {a b : Lift x} {γ η : Z2 G U}
    (e : corrected f y κ m a γ) (d : corrected f y κ n b η) (g h : G) :
    γ.val (g,h) - η.val (g,h) = weil ((diff a b).val g) (g • y.val h) := by
  rw [e.2,d.2,← map_smul m.two,← map_smul n.two,m.weil_eq,n.weil_eq,
    sub_sub_sub_cancel_right,← weil_sub,residual_sub]

theorem cup (u v : C) : ∃ γ : Z2 G U,
    unitsRepH2Equiv K (H2pi _ _ γ) =
      X.torsionWeilBrauerPairing 2 (two_unit K) (H1pi _ _ u) (H1pi _ _ v) ∧
    ∀ g h : G, γ.val (g,h) = weil (u.val g) (g • v.val h) := by
  rw [torsionWeilBrauerPairing_apply,h2MuToBr_muNRepH2Equiv_eq_explicitCoeff2,
    torsionH1WeilPairing_eq_explicitCup11,QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply,explicitCup11_mk,explicitCoeff2_mk]
  refine ⟨_,rfl,fun g h => ?_⟩
  erw [cocyclesMap2_apply]
  rfl

def term (a b : Lift x) : Br K :=
  X.torsionWeilBrauerPairing 2 (two_unit K) (H1pi _ _ (diff a b)) (H1pi _ _ y)

/-- Pairwise cancellation takes place before passage to H². -/
theorem cancel {a b : Lift x} {γ η : Z2 G U}
    (e : corrected f y κ m a γ) (d : corrected f y κ n b η) :
    unitsRepH2Equiv K (H2pi _ _ γ) - unitsRepH2Equiv K (H2pi _ _ η) = term y a b := by
  obtain ⟨w,t,j⟩ := cup (diff a b) y
  have eq : γ - η = w := by
    apply Subtype.ext
    funext ⟨g,h⟩
    exact (subtract f y κ m n e d g h).trans (j g h).symm
  rw [← map_sub,← map_sub (H2pi G U),eq,t]
  rfl

/-- Given a corrected cocycle on one curve, construct the corrected
cocycle on every other curve admitting a local lift. -/
theorem extend {a b : Lift x} {γ : Z2 G U}
    (e : corrected f y κ m a γ) (d : b.onCurve n) :
    ∃ η, corrected f y κ n b η := by
  obtain ⟨w,_,j⟩ := cup (diff a b) y
  refine ⟨γ-w,d,fun g h => ?_⟩
  change γ.val (g,h) - w.val (g,h) = _
  rw [e.2,j,← map_smul m.two,← map_smul n.two,m.weil_eq,n.weil_eq,← residual_sub a b f,weil_sub]
  abel

end Delta
end
end CasselsRelations.Arith

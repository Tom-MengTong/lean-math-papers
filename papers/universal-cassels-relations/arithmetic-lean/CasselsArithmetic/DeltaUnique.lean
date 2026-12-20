module

public import CasselsArithmetic.DeltaKummer
public import CasselsArithmetic.DeltaCancel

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
  {m : Mark X Y} {n : Mark X Z}

theorem chain (y : C) (a b c : Lift x) :
    term y a b + term y b c = term y a c := by
  rw [term,term,term,← AddMonoidHom.add_apply,← map_add,← telescope a b c]
  rfl

theorem choice_zero [DecidableEq K] {y : C} {a b : Lift x}
    (u : a.onCurve m) (v : b.onCurve m) (p : point m y) : term y a b = 0 := by
  rw [term,← Plane.brauer _ m.injective]
  exact weil_kummer_zero _ _ _ ((point_iff m _).mp (on_curve_sub m a b u v))
    ((point_iff m _).mp p)

theorem independent [DecidableEq K] {y : C} {a b a' b' : Lift x}
    (ha : a.onCurve m) (hb : b.onCurve n) (ha' : a'.onCurve m) (hb' : b'.onCurve n)
    (p : point m y) (q : point n y) : term y a b = term y a' b' := by
  rw [← chain y a a' b,choice_zero ha ha' p,zero_add,← chain y a' b' b,
    choice_zero hb' hb q,add_zero]

/-- A relative value defined entirely by the two Kummer conditions.
Neither a common cochain nor a global correction occurs here. -/
def Value (m : Mark X Y) (n : Mark X Z) (x y : C) (c : Br K) : Prop :=
  ∃ a b : Lift x, a.onCurve m ∧ b.onCurve n ∧ term y a b = c

theorem unique [DecidableEq K] {y : C} (p : point m x) (q : point n x)
    (u : point m y) (v : point n y) : ∃! t, Value m n x y t := by
  obtain ⟨a,i⟩ := exists_lift m p
  obtain ⟨b,j⟩ := exists_lift n q
  refine ⟨_,⟨a,b,i,j,rfl⟩,?_⟩
  rintro _ ⟨c,d,k,l,rfl⟩
  exact independent k l i j u v

theorem agrees {y : C} {a b : Lift x} {γ η : Z2 G U}
    {f : Raised x} {κ : G × G → U}
    (e : corrected f y κ m a γ) (d : corrected f y κ n b η) :
    Value m n x y (unitsRepH2Equiv K (H2pi _ _ γ) - unitsRepH2Equiv K (H2pi _ _ η)) :=
  ⟨a,b,e.1,d.1,(cancel _ _ _ _ _ e d).symm⟩

end Delta
end
end CasselsRelations.Arith

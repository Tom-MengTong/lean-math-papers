module

public import CasselsArithmetic.DeltaClass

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

variable [CharZero K] [X.IsElliptic] {m : Mark X Y} {n : Mark X Z}

theorem Value.add_left {x y z : C} {c d : Br K} (p : Value m n x z c) (q : Value m n y z d) :
    Value m n (x+y) z (c+d) := by
  obtain ⟨a,b,i,j,rfl⟩ := p
  obtain ⟨u,v,s,t,rfl⟩ := q
  refine ⟨plus a u,plus b v,plus_curve i s,plus_curve j t,?_⟩
  rw [term,term,term,plus_diff,← AddMonoidHom.add_apply,← map_add]
  rfl

theorem Value.add_right [Y.IsElliptic] [Z.IsElliptic] [DecidableEq K]
    {x y z : C} {c d : Br K} (p : Value m n x y c) (q : Value m n x z d)
    (i : point m z) (j : point n z) : Value m n x (y+z) (c+d) := by
  obtain ⟨a,b,r,s,rfl⟩ := p
  obtain ⟨u,v,h,k,rfl⟩ := q
  refine ⟨a,b,r,s,?_⟩
  rw [independent h k r s i j,term,term,term,← map_add]
  rfl

theorem Value.zero_right {x y : C} {c : Br K} (p : Value m n x y c) (e : H1pi _ _ y = 0) :
    c = 0 := by
  obtain ⟨a,b,_,_,rfl⟩ := p
  rw [term,e,map_zero]

theorem Value.zero_left [Y.IsElliptic] [Z.IsElliptic] [DecidableEq K]
    {x y : C} {c : Br K} (p : Value m n x y c) (e : H1pi _ _ x = 0)
    (i : point m y) (j : point n y) : c = 0 := by
  obtain ⟨a,b,r,s,rfl⟩ := p
  obtain ⟨d,u,v⟩ := trivial_lift (m := m) (n := n) e
  exact (independent r s u v i j).trans (choice_zero u u i)

theorem Value.two {x y : C} {c : Br K} (p : Value m n x y c) : (2:ℕ) • c = 0 := by
  obtain ⟨a,b,_,_,rfl⟩ := p
  exact X.nsmul_torsionWeilBrauerPairing 2 (two_unit K) _ _

end Delta
end
end CasselsRelations.Arith

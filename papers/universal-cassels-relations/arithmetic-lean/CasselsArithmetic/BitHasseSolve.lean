module

public import CasselsArithmetic.BitHasseTriangular
public import CasselsArithmetic.BitHasseRestriction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "U" => KummerCoeff ℚ 2
local notation "H" => Z1 G U
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000

variable {x : Z1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)} (τ : Places)
def SplitAt (τ : Places) (x : H) (v : Place) : Prop :=
  ∀ g, label x (absoluteGaloisGroupMap (τ v) g) = 0

def Supplies (τ : Places) (x : H) : Prop :=
  ∀ {c : Chain ℚ} (k : Closed c),
    (∀ v, SplitAt τ x v → Exact (res (τ v) c)) → ∃ y : H, image k = image (closed_cup x y)

/-- Here the quotient has been tested everywhere, the second
coordinate only at split places. -/
theorem solve (z : Triangle x) (s : Supplies τ x)
    (a : ∀ v, Exact (res (τ v) z.a))
    (b : ∀ v, SplitAt τ x v → Exact (res (τ v) z.b)) :
    Solution z := by
  obtain ⟨t,u,w⟩ := hasse z.first τ a
  have m := closed_adjusted z u w
  obtain ⟨y,e⟩ := s m (fun v i => split_adjusted z (τ v) i (b v i) t)
  exact adjust_exact z u w y (exact_sub m (closed_cup x y) e)

end BitHasse
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.FourLiftPoint
public import CasselsArithmetic.FourLiftLocal
public import CasselsArithmetic.FourLiftAxes
public import CasselsArithmetic.BitHasseSupply

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourLift
open Delta Mixed BitHasse Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure} [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "W" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 4
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "α" => test (Tnz r D)
local notation "β" => test (Pnz h hg)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable (τ : Places)
include h hg
/-- A global cocycle lifting an arbitrary chosen ordinary two-Selmer
representative. The cocycle is not required to be locally Kummer at level four. -/
theorem exists_global (x : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2)
    {z : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    (e : H1pi _ _ z = x.val) : Nonempty (Lift z) := by
  obtain ⟨f⟩ := FourLift.raise z
  have p : ∀ v, BitHasse.At τ (obstruction f) v := by
    intro v
    obtain ⟨a,_⟩ := local_lift τ x e v
    exact local_exact f τ v a
  obtain ⟨d,c,w⟩ := exact_plane (basis h hg) (obstruction f) τ (five_supplies hg τ) p
  exact adjust f d c w

end FourLift
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.BlockReference
public import CasselsArithmetic.BlockRows
public import CasselsArithmetic.ScalePair

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open LinearMap

variable {I U : Type} [Fintype I] [AddCommGroup U] [Module F U]
    {o : Old I} {A : Flag U} {B : Rows A I}
    {T : Family U} {s : Row} {τ : Places}

/-- Pointwise arithmetic input. No opposite matrix, prescribed value,
or assertion about prime supply appears here. -/
def AtTwist (o : Old I) (s : Row) (τ : Places) (B : Rows A I) (T : Family U) : Prop :=
  ∀ {n L q D G}, Aligned (n := n) o L q D → Plane.Common o L q D τ G →
    ∀ {r} (a : Vec r →ₗ[F] Vec n), Function.Injective a → ker G.val = range a →
    ∃ S, T n r D S ∧ Reads s D τ L q (S B.ref).1 ∧ LocalRead o L q a B S

theorem comparison (c : Certified s o.d) (w : covered o s)
    (localData : AtTwist o s τ B T) :
    Comparison o (Twist.paired o τ (Signed.realized s τ)) B T := by
  intro n L q D G K al data r a inj rad
  obtain ⟨S,t,ev,reads⟩ := localData al data.1 a inj rad
  exact ⟨S,t,(reference c w al data.2 _).mp ev,fun u => KK al (reads.1 u),
    KH reads, HH al reads⟩

theorem from_local (c : Certified s o.d) (w : covered o s)
    (localData : AtTwist o s τ B T) : Realization A (inClass o T) :=
  Signed.from_comparison B c w τ (comparison c w localData)

end Blocks42
end
end CasselsRelations.Arith

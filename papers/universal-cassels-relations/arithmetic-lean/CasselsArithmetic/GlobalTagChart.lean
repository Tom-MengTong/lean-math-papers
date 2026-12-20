module

public import CasselsArithmetic.GlobalTagLabels
public import CasselsArithmetic.GlobalTagSmall

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame Blocks42
variable {I : Type} [Fintype I] {n m D : ℕ} {L : Tail n I} {q : Site n I → ℕ}
    {r : Row} {τ : Places} {h : Good r D}
    [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
    (z : Chart r D τ L q h)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

theorem left_tag (x : Vec n) :
    Secondary (Delta.toTwo τ z.degree (z.into x)).val (sourceRep q L x) := by
  obtain ⟨u,p,t⟩ := z.read x
  exact signed h z.ψ z.d z.bij (z.l x) p t

theorem right_tag {a : Vec m →ₗ[F] Vec n} {l} (k : z.Above a l) (x : Vec m) :
    Primary (Delta.toTwo τ z.degree (l x)).val (targetRep q L (a x)) := by
  obtain ⟨u,p,t⟩ := k x
  exact ⟨u,p,(toTwo_read z.degree (l x)).trans t⟩

end GlobalTag
end
end CasselsRelations.Arith

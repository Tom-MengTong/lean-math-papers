module

public import CasselsArithmetic.BlockBoundary
public import CasselsArithmetic.BlockSplit

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open TauCeti ContCohomology WeierstrassCurve LinearMap
variable {I : Type} [Fintype I] {o : Old I} {n r D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {G : Alt n} {h : Good s D}
    [(Xcurve s D).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic]
    (z : Chart s D τ L q h) {a : Vec r →ₗ[F] Vec n}

/-- A section of the prescribed primary labels in the actual ordinary
Selmer group, with no choice of secondary coordinates prescribed. -/
def Chart.Above (a : Vec r →ₗ[F] Vec n)
    (l : Vec r →+ (Xcurve s D).selmerGroup (L := Loc) τ z.ψ.dual.degree) : Prop :=
  ∀ x, ∃ u : ℚˣ, (u:ℚ) = targetRep q L (a x) ∧ z.proj (l x) = value u

theorem Chart.section_exists (c : Certified s o.d) (w : covered o s)
    (al : Aligned o L q D) (p : Plane.Common o L q D τ G)
    (rad : ker G.val = range a) : ∃ l, z.Above a l := by
  apply section_on (selmer_two z.degree)
  intro x
  apply z.lift c w al p
  rw [← mem_ker,rad]
  exact ⟨x,rfl⟩

set_option maxHeartbeats 1100000 in
/-- Every such section gives a basis after quotienting by the
rational torsion image. The K coordinates are the ones on which
Chart.restriction computes the pairing. -/
theorem Chart.basis (c : Certified s o.d) (w : covered o s)
    (al : Aligned o L q D) (p : Plane.Common o L q D τ G)
    (inj : Function.Injective a) (rad : ker G.val = range a)
    {l} (e : z.Above a l) :
    Function.Bijective (z.left.coprod (z.quot.comp l)) := by
  apply Blocks42.basis z.left (z.quot.comp l) z.right z.exact.1 z.exact.2.1
  · intro x eq
    obtain ⟨u,hu,t⟩ := e x
    exact inj ((z.detect al (l x) eq hu t).trans (map_zero a).symm)
  · obtain ⟨_,b⟩ := (p s c w).1
    have sz := b.1
    rw [ker_count a inj rad] at sz
    exact (card_ordinary_two (W := Xcurve s D) τ h.only_two.2 z.degree).trans sz

end Blocks42
end
end CasselsRelations.Arith

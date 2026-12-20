module

public import CasselsArithmetic.OldPoints
public import CasselsArithmetic.Residue

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I}
  {J : Type} {f : J → ℕ} {p : ℕ} [Fact p.Prime]

/-- The list of split divisors needed for local duality. The test does
not prescribe a basis for the kernel of the residue matrix. -/
structure ReadCover (o : Old I) (D : ℕ) (f : J → ℕ) : Prop where
  admissible : Admissible o D
  split : ∀ p : ℕ, p.Prime → (p ∣ D ∧ nb p 5 = 0 ↔ ∃ i, f i = p)
  roots : ∃ g, SplitData D f g
  away : ∀ {r : Row}, covered o r → ∀ i, Away r (f i)

theorem cover_hits (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f)
    (v : covered o r) (hp : 2 < p) (np : p ≠ 5) (out : ∀ j, p ≠ f j)
    {z : ℤ_[p]} (hz : IsUnit z) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    hit (coeffA r D) (coeffB r D) (z:ℚ_[p]) ∧
    hit (-2*coeffA r D) (coeffT r D) (z:ℚ_[p]) := by
  apply odd_hits_admissible h c s.admissible v hp np _ hz
  intro u
  obtain ⟨j,ej⟩ := (s.split p Fact.out).mp u
  exact out j ej.symm

end
end CasselsRelations.Arith

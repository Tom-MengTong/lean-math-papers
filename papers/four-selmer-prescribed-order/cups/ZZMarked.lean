import ZZOnCurve

/-! Before assuming (L), read the restriction of the genuine pairing
on the marked divisor classes. This also applies to a matrix from
any presentation of the whole quotient. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction CasselsRelations.Arith
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

def OnMarks {n : ℕ} (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool)
    (l k : ℤ) (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1))
    (ρ : CasselsRelations.Arith.Places) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p →
    ∃ _he : (model ν l k p (twist m)).IsElliptic,
      Aligned (width l k p) p (affineValue l k p) m (D m p) ∧
      ∃ (f : Atlas τ σ ν l k p m (D m p))
        (u : Absolute.Complete (model ν l k p (twist m)) ρ),
        ∀ x y, Split.first u (f.map x) (f.map y) = (D m p).B.val x y

variable {n h : ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {D : Data (n+1)} {ρ : CasselsRelations.Arith.Places}

theorem CurveData.on_marks (H : CurveData τ σ ν l k P Q h D ρ) :
    OnMarks τ σ ν l k P Q h D ρ := by
  intro m p i
  obtain ⟨he,a,f,π,u,e,_,b⟩ := H m p i
  refine ⟨he,a,f,u,fun x y => ?_⟩
  rw [b,e,e]

set_option maxHeartbeats 1200000
theorem on_marks_iff (ρ : CasselsRelations.Arith.Places)
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (S : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (R : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m) :
    OnMarks τ σ ν l k P Q h D ρ ↔ TangentData τ σ ν l k P Q h D := by
  have E (m p) (i : Input P Q (n+1) h l k m p)
      [(model ν l k p (twist m)).IsElliptic]
      (a : Aligned (width l k p) p (affineValue l k p) m (D m p))
      (f : Atlas τ σ ν l k p m (D m p))
      (u : Absolute.Complete (model ν l k p (twist m)) ρ)
      (x y : Space (D m p).a (D m p).b) :
      Split.first u (f.map x) (f.map y) =
      fullValue ν l k p (twist m) (f.map x) (f.map y) := by
    have s := S _ i.1 _ i.2.1
    let e := Atlas.classes z.pool i.1 s a f
    exact (Split.actual_entries u z old i.2.1 i.1 s a f (R _ i.1 _ i.2.1) (e x) (e y)).trans
      ((cosetRep.self (e x)).read s (cosetRep.self (e y))).symm
  constructor
  · intro r m p i
    obtain ⟨he,a,f,u,b⟩ := r m p i
    refine ⟨he,(fullRead_iff z old i.2.1 i.1 (S _ i.1 _ i.2.1)
      (R _ i.1 _ i.2.1)).mp ⟨a,f,?_⟩⟩
    exact fun x y => (b x y).symm.trans (E m p i a f u x y)
  intro r m p i
  obtain ⟨he,g⟩ := r m p i
  have s := S _ i.1 _ i.2.1
  obtain ⟨a,f,b⟩ := (fullRead_iff z old i.2.1 i.1 s (R _ i.1 _ i.2.1)).mpr g
  let u := Split.actual s ν ρ
  exact ⟨he,a,f,u,fun x y => (E m p i a f u x y).trans (b x y).symm⟩

#print axioms CurveData.on_marks
#print axioms on_marks_iff
end FourSelmer.Pick

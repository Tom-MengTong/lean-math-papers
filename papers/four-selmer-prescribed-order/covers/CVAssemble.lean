import CVDecomp
import CVRows
/-! Construct an additive chart, then read both axes of that chart back
as the stated triples. The Kummer directions have dimension two. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}
  [(model ν l k p (twist m)).IsElliptic]

abbrev LocalL (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p : ℕ)
    (m : List ℕ) [(model ν l k p (twist m)).IsElliptic] :=
  FullAt (model ν l k p (twist m)) τ σ (2*twist m*leftShift ν l p)
    (2*twist m*rightShift ν l k p) p (affineValue l k p) m

/-- The geometric input involves one quotient pairing, without an
identification of any matrix or a choice of Selmer coordinates. -/
def PolarAt (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p : ℕ)
    (m : List ℕ) [(model ν l k p (twist m)).IsElliptic] : Prop :=
  ∃ (T : Type) (_ : AddCommGroup T), ∃ D : ShaForm (model ν l k p (twist m)) τ σ T,
    CasselsOn (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p) D

set_option maxHeartbeats 800000 in
theorem mark_of_full (s : RowSize l k p (twist m)) (nd : m.Nodup) (hl : m.length = n+1)
    (L : LocalL τ σ ν l k p m) (G : PolarAt τ σ ν l k p m) :
    ∃ f : MarkQ τ σ ν l k n p m, f.Named ∧ f.ClassicalFormula := by
  let d := lay (n+1) (width l k p) p (affineValue l k p) m 0
  have a : Aligned (width l k p) p (affineValue l k p) m d := laid_out _
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  have e := Family.separated hd hp hm (s.sum ν)
  obtain ⟨r,hr⟩ := L.section_map e a s.free rfl nd
  have u := L.unique_indices e a s.free rfl hl r hr
  obtain ⟨g,hg⟩ := section_mark _ (torsionPart_zero _ τ σ) (s.part τ σ ν)
    (Tier.exponent _ _ _) r u
  obtain ⟨T,ht,D,H⟩ := G
  let f : MarkQ τ σ ν l k n p m := ⟨T,g,D⟩
  refine ⟨f,⟨?_,?_⟩,H⟩
  · intro x A
    have hx := hr (x,0)
    dsimp only [ProductClass] at hx
    erw [supportsOf_left,label_empty,Nat.cast_one,mul_one,←hg] at hx
    exact hx
  · intro x A
    have hx := hr (0,x)
    dsimp only [ProductClass] at hx
    erw [supportsOf_right,label_empty,Nat.cast_one,one_mul,←hg] at hx
    exact hx

#print axioms mark_of_full
end FourSelmer.Pick

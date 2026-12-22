import XHValue

/-! Orthogonality against full two-Selmer is equivalent to the
marked-class test after translation by a rational two-torsion class. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}

def Covered (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ)
    [(model ν l k p d).IsElliptic] : Prop :=
  ∀ x : Two (model ν l k p d) τ σ, ∃ u, cosetRep x u

def fullNull (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ)
    [(model ν l k p d).IsElliptic] :=
  {x : Two (model ν l k p d) τ σ // ∀ y, fullValue ν l k p d x y = 0}

theorem LocalL.covered {m : List ℕ} {n h : ℕ} {Q : Finset ℕ}
    [(model ν l k p (twist m)).IsElliptic] (L : LocalL τ σ ν l k p m)
    (q : Pool8 h Q) (hm : m ∈ tuples (n+1) Q) : Covered τ σ ν l k p (twist m) := by
  intro x
  obtain ⟨I,⟨u,y,e,h⟩,_⟩ := L.covers x
  exact ⟨⟨y,Indexed.member q hm (ν:=ν) (l:=l) (k:=k) (I:=I) ⟨u,e⟩⟩,h⟩

variable [(model ν l k p d).IsElliptic]
    (s : RowSize l k p d) (C : Covered τ σ ν l k p d)
include s C

theorem Covered.null_iff {x : Two (model ν l k p d) τ σ}
    {u : markedSet τ σ ν l k p d} (h : cosetRep x u) :
    (∀ y, fullValue ν l k p d x y = 0) ↔ ∀ v, pairingAt u v = 0 := by
  constructor
  · intro e v
    exact (h.read s (cosetRep.self v)).symm.trans (e _)
  intro e y
  obtain ⟨v,g⟩ := C y
  exact (h.read s g).trans (e _)

theorem Covered.null_card :
    Nat.card (fullNull τ σ ν l k p d) = 4 * Nat.card (nullSet τ σ ν l k p d) := by
  let f : nullSet τ σ ν l k p d × torsionPart (model ν l k p d) τ σ →
      fullNull τ σ ν l k p d := fun z =>
    ⟨translate (z.1.val,z.2),(C.null_iff s (cosetRep.translate_pair _ _)).mpr z.1.property⟩
  have e : Function.Bijective f := by
    constructor
    · rintro ⟨x,t⟩ ⟨y,w⟩ eq
      have a : (x.val,t) = (y.val,w) := s.translates ν τ σ (congrArg Subtype.val eq)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst a)) (Prod.mk.inj a).2
    intro x
    obtain ⟨u,h⟩ := C x.val
    refine ⟨(⟨u,(C.null_iff s h).mp x.property⟩,⟨_,h⟩),Subtype.ext ?_⟩
    exact add_sub_cancel _ _
  rw [←Nat.card_eq_of_bijective f e,Nat.card_prod,s.part,mul_comm]

#print axioms LocalL.covered
#print axioms Covered.null_iff
#print axioms Covered.null_card
end FourSelmer.Pick

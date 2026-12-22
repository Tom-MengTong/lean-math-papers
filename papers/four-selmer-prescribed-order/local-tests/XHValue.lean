import XSApp

/-! Lift the intrinsic, geometric reading to all pairs of actual
two-Selmer classes. The extension is obtained by removing rational
two-torsion, and does not require a selected listing of the primes.
The default in the absence of representatives is irrelevant on rows
satisfying (L). -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]

def cosetRep (x : Two (model ν l k p d) τ σ)
    (u : markedSet τ σ ν l k p d) : Prop :=
  x-u.val ∈ torsionPart _ τ σ

def fullValue (ν : Bool) (l k : ℤ) (p d : ℕ) [(model ν l k p d).IsElliptic]
    (x y : Two (model ν l k p d) τ σ) : Bit :=
  if h : ∃ u, cosetRep x u then
    if g : ∃ v, cosetRep y v then pairingAt h.choose g.choose else 0
  else 0

theorem cosetRep.same {x : Two (model ν l k p d) τ σ}
    {u v : markedSet τ σ ν l k p d} (h : cosetRep x u)
    (s : RowSize l k p d) (g : cosetRep x v) : u = v := by
  obtain ⟨_,t⟩ := s.pivotal ν
  apply Subtype.ext
  apply t.rigid s u.property v.property
  simpa only [sub_sub_sub_cancel_left] using (torsionPart _ τ σ).sub_mem g h

theorem cosetRep.self (x : markedSet τ σ ν l k p d) : cosetRep x.val x := by
  rw [cosetRep,sub_self]
  exact (torsionPart _ τ σ).zero_mem

theorem cosetRep.read {x y : Two (model ν l k p d) τ σ}
    {u v : markedSet τ σ ν l k p d} (h : cosetRep x u)
    (s : RowSize l k p d) (g : cosetRep y v) :
    fullValue ν l k p d x y = pairingAt u v := by
  have hx : ∃ u, cosetRep x u := ⟨u,h⟩
  have hy : ∃ v, cosetRep y v := ⟨v,g⟩
  rw [fullValue,dite_eq_left hx,dite_eq_left hy,hx.choose_spec.same s h,hy.choose_spec.same s g]

theorem cosetRep.translate_pair (u : markedSet τ σ ν l k p d)
    (t : torsionPart (model ν l k p d) τ σ) : cosetRep (translate (u,t)) u := by
  change u.val+t.val-u.val ∈ torsionPart _ τ σ
  rw [add_sub_cancel_left]
  exact t.property

#print axioms cosetRep.same
#print axioms cosetRep.read
#print axioms cosetRep.translate_pair
end FourSelmer.Pick

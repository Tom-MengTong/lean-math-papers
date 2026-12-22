import ULReduction
import EVFinal

/-! No additional presentation choices: the increasing position
maps are determined by the marked supports. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h t U : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame n} {D : Data (n+1)}

lemma positions_dim {a : ℕ} {f : Fin a ↪o Fin n} {s : Finset (Fin n)}
    (e : ∀ i, i ∈ Set.range f ↔ i ∈ s) : a = s.card := by
  have he : univ.image f = s := by ext i; simpa [Set.mem_range] using e i
  exact (Fintype.card_fin a).symm.trans
    (card_univ.symm.trans ((card_image_of_injective _ f.injective).symm.trans
      (congrArg card he)))

lemma Aligned.layout (a : Aligned t p U m d) :
    ∃ B, d = lay n t p U m B := by
  obtain ⟨b,c,f,g,B⟩ := d
  have w : ∀ i, i ∈ Set.range f ↔ i ∈ leftSlots n t p U m :=
    fun i => (a.left i).trans (slots_mem i).symm
  have y : ∀ i, i ∈ Set.range g ↔ i ∈ rightSlots n t U m :=
    fun i => (a.right i).trans (slots_mem i).symm
  have hb := positions_dim w
  have hc := positions_dim y
  subst b c
  have ef : f = wIndex n t p U m :=
    orderEmbOfFin_unique' rfl (fun i => (w _).mp (Set.mem_range_self i))
  have eg : g = yIndex n t U m :=
    orderEmbOfFin_unique' rfl (fun i => (y _).mp (Set.mem_range_self i))
  subst f g
  exact ⟨B,rfl⟩

def Universal (ν : Bool) (l k : ℤ) (P Q : Finset ℕ) (h : ℕ) (D : Data (n+1)) : Prop :=
  ∀ m p, Input P Q (n+1) h l k m p → UniformReadings ν l k p m (D m p)

theorem TangentData.inverse (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (r : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m)
    (e : TangentData τ σ ν l k P Q h D) :
    Computation ν l k P Q h D ∧ Universal ν l k P Q h D ∧ HonestRows P Q h ν l k D := by
  refine ⟨?_,?_,?_⟩ <;> intro m p i <;> obtain ⟨he,g⟩ := e m p i
  · have G := TangentRow.compute z old i.2.1 i.1 (s _ i.1 _ i.2.1) (r _ i.1 _ i.2.1) g
    obtain ⟨B,E⟩ := Aligned.layout g.layout
    exact ⟨B,E ▸ G,E⟩
  · exact TangentRow.every z old i.2.1 i.1 (s _ i.1 _ i.2.1) (r _ i.1 _ i.2.1) g
  · exact (TangentRow.every z old i.2.1 i.1 (s _ i.1 _ i.2.1)
      (r _ i.1 _ i.2.1) g).honest g.layout

#print axioms Aligned.layout
#print axioms TangentData.inverse
end FourSelmer.Pick

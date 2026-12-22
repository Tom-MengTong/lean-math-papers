import TTPositions
import TTLabel

/-! The exact remaining implication in the local hypothesis:
only the first Kummer coordinate normalized at two primes has
to be considered. The uniqueness clause is automatic. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h r : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]
  (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (R : LinkedRow l k p m)
  (t : Pivotal ν l k p (twist m) r)
include z hm s R

theorem indexed_rigid {x y : Two (model ν l k p (twist m)) τ σ}
    {I J : LabelPair} (u : Indexed ν l k p m I x) (v : Indexed ν l k p m J y)
    (g : x-y ∈ torsionPart _ τ σ) : x = y ∧ I = J := by
  obtain ⟨_,w⟩ := s.pivotal ν
  obtain rfl := w.rigid s (u.member z.pool hm) (v.member z.pool hm) g
  exact ⟨rfl,indexed_unique hm z s R u v⟩

include t in
theorem localL_iff :
    LocalL τ σ ν l k p m ↔
    ∀ x : Two (model ν l k p (twist m)) τ σ,
      t.test s x = 0 → x ∈ markedSet τ σ ν l k p (twist m) := by
  constructor
  · intro L x hx
    obtain ⟨I,⟨u,y,e,h⟩,_⟩ := L.covers x
    have hy := Indexed.member z.pool hm (ν:=ν) (l:=l) (k:=k) (I:=I) (x:=y) ⟨u,e⟩
    exact (t.test_inj s h (hx.trans (t.normal s hy).symm)).symm ▸ hy
  intro h
  refine ⟨fun _ v => (R _ v).realize τ σ ν z.pool hm s,?_⟩
  intro x
  obtain ⟨y,⟨hy,e⟩,_⟩ := t.normalize s x
  obtain ⟨I,u⟩ := to_positions z.pool hm (h y e)
  refine ⟨I,⟨u.1,y,u.2,hy⟩,?_⟩
  rintro J ⟨a,v,b,w⟩
  have diff : v-y ∈ torsionPart _ τ σ := by
    simpa only [sub_sub_sub_cancel_left] using (torsionPart _ τ σ).sub_mem hy w
  exact (indexed_rigid z hm s R (x:=v) (I:=J) ⟨a,b⟩ u diff).2

#print axioms indexed_rigid
#print axioms localL_iff
end FourSelmer.Pick

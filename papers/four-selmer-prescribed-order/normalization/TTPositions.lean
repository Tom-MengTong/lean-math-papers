import ITMake

/-! Translate between the marked subset and the indexed representatives
used in the statement of the local hypothesis. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} [(model ν l k p (twist m)).IsElliptic]

abbrev Indexed (ν : Bool) (l k : ℤ) (p : ℕ) (m : List ℕ)
    [(model ν l k p (twist m)).IsElliptic] (I : LabelPair)
    (x : Two (model ν l k p (twist m)) τ σ) :=
  admissibleSets p (affineValue l k p) m I ∧
    ProductClass (Urow ν l p m) (Vrow ν l k p m) m I x

variable (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q)
  {x : Two (model ν l k p (twist m)) τ σ} {I J : LabelPair}
include H hm

theorem Indexed.member (e : Indexed ν l k p m I x) :
    x ∈ markedSet τ σ ν l k p (twist m) := by
  have f := primeFactors_twist H.basic hm
  exact ⟨(primes m I.1,primes m I.2),⟨label_pos f e.1.1,label_pos f e.1.2.1,
    (label_sum (pairwise_distinct H.basic hm) e.1.2.1).trans e.1.2.2⟩,e.2⟩

theorem to_positions (e : x ∈ markedSet τ σ ν l k p (twist m)) :
    ∃ I, Indexed ν l k p m I x := by
  obtain ⟨L,u,v⟩ := e
  have f := primeFactors_twist H.basic hm
  obtain ⟨h₁,e₁⟩ := positions_pos f u.1
  obtain ⟨h₂,e₂⟩ := positions_pos f u.2.1
  have y := label_sum (pairwise_distinct H.basic hm) h₂
  rw [e₂,u.2.2] at y
  refine ⟨(positionsOf m L.1,positionsOf m L.2),⟨h₁,h₂,y.symm⟩,?_⟩
  dsimp only [ProductClass,labelOf]
  rw [e₁,e₂]
  exact v

omit H in
theorem indexed_unique (z : Scope P Q l k h) (s : RowSize l k p (twist m))
    (r : LinkedRow l k p m) (i : Indexed ν l k p m I x) (j : Indexed ν l k p m J x) :
    I = J := by
  let d := lay (n+1) (width l k p) p (affineValue l k p) m 0
  have a : Aligned (width l k p) p (affineValue l k p) m d := laid_out _
  obtain ⟨f⟩ := LinkedRow.atlas (ν:=ν) (τ:=τ) (σ:=σ) z hm s r a
  have hl := ((mem_tuples _ _ _).mp hm).1
  obtain ⟨v,rfl⟩ := a.sets_onto s.free rfl hl i.1
  obtain ⟨w,rfl⟩ := a.sets_onto s.free rfl hl j.1
  obtain ⟨hd,hp,hM⟩ := s.shifts ν
  have e := Family.separated hd hp hM (s.sum ν)
  have ve : f.map v = x := ProductClass.unique (f.named v) i.2 e
  have we : f.map w = x := ProductClass.unique (f.named w) j.2 e
  rw [f.inj (ve.trans we.symm)]

#print axioms Indexed.member
#print axioms to_positions
#print axioms indexed_unique
end FourSelmer.Pick

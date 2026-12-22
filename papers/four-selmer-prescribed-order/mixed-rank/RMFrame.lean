import RMKernel
import AllTangents
/-! Verify the formal-column presentation for the actual greedy bases,
with pivot indices enumerated by their primes. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid FourSelmer.Chart
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
open scoped Classical
variable {n h p t U : ℕ} {d : Frame (n+1)} {m : List ℕ}
  {ν : Bool} {l k : ℤ} {P Q : Finset ℕ}

lemma loose_targets (A : Aligned t p U m d) (hl : m.length = n+1)
    {q : ℕ} (hq : q ∈ m.toFinset) (hc : jacobiSym (U:ℤ) q = 1) :
    q ∈ primes m (piv t U m) ∨
      ∃ j, q ∈ ySupport t U m d.right (Pi.basisFun Bit _ j) ∧
      ∀ i ∈ ySupport t U m d.right (Pi.basisFun Bit _ j), i ≠ q → i ∈ primes m (piv t U m) := by
  rw [←all_primes] at hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  by_cases hv : i ∈ piv t U m
  · exact Or.inl (mem_image_of_mem _ hv)
  have hu : i ∈ free t U m := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,hc⟩,hv⟩
  rw [←right_points A hl] at hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hu
  right
  refine ⟨j,?_⟩
  rw [basic_Y]
  refine ⟨mem_insert_self _ _,fun r hr hn => ?_⟩
  have he := (mem_insert.mp hr).resolve_left hn
  exact image_mono _ (borrow_sub _ _ _ _) he

lemma actual_index (A : Aligned t p U m d)
    (nd : m.Nodup) : Function.Injective (point t U m ∘ d.left) := by
  intro i j he
  apply d.left.injective
  apply atIndex_inj (n+1) (piv t U m)
  have hm (x : Fin d.a) : atIndex (n+1) (piv t U m) (d.left x) ∈ range m.length :=
    (mem_filter.mp ((A.left _).mp (Set.mem_range_self x))).1
  exact inj_entry nd (Subset.refl _) (hm i) (hm j) he

lemma actual_rows (A : Aligned t p U m d) (hl : m.length = n+1)
    (hp : ∀ q ∈ m.toFinset, q.Prime) (pos : 0 < l*(p:ℤ)+k) :
    univ.image (point t U m ∘ d.left) = left (panel ν l k m) m.toFinset p := by
  change univ.image (entry m ∘ (atIndex (n+1) (piv t U m) ∘ d.left)) = _
  rw [←image_image,left_points A hl]
  ext q
  rw [left,positivePositions,mem_image,mem_filter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hq := List.mem_toFinset.mpr (entry_in (mem_range.mp hi))
    exact ⟨hq,(mask (hp _ hq) p pos ν m).1.mpr he⟩
  · rintro ⟨hq,hc⟩
    have hg := (mask (hp _ hq) p pos ν m).1.mp hc
    rw [←all_primes] at hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨i,mem_filter.mpr ⟨hi,hg⟩,rfl⟩

def presentation (z : Scope P Q l k h) (old : Place.Old Q l k)
    (hm : m ∈ tuples (n+1) Q) (hp : p ∈ P)
    (a : Aligned (width l k p) p (affineValue l k p) m d) (b : MixedRule ν l k p m d) :
    Columns d (panel ν l k m) (constants ν k m) p m.toFinset
      (primes m (piv (width l k p) (affineValue l k p) m)) := by
  have hl := ((mem_tuples _ _ _).mp hm).1
  have ht : ∀ q ∈ m.toFinset, q.Prime := fun q hq => (z.pool.in_tuple hm q hq).1
  have pos := z.positive p hp
  let t := width l k p
  let U := affineValue l k p
  refine ⟨point t U m ∘ d.left, fun j => ySupport t U m d.right (Pi.basisFun Bit _ j),
    actual_index a (pairwise_distinct z.pool.basic hm),actual_rows a hl ht pos,?_,?_⟩
  · intro q hq hc
    exact loose_targets a hl hq ((mask (ht q hq) p pos ν m).2.mp hc)
  · intro i j
    have hq := List.mem_toFinset.mpr (entry_in (mem_range.mp
      (mem_filter.mp ((a.left _).mp (Set.mem_range_self i))).1))
    exact (mixed_formula z old hp hm a b i j).trans (formal (ht _ hq) _ p)

#print axioms presentation
end FourSelmer.Diag

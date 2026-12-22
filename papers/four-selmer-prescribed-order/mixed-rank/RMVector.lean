import RMColumns
/-! Vectors satisfying the extra equations give distinct charged
supports. The target at q depends on the fixed matrix and the support,
not on p, the column basis or its pivots. -/
open Finset Module FourSelmer.Replace FourSelmer.Chart FourSelmer.Flip
namespace FourSelmer.Diag
noncomputable section
open scoped Classical

def wants (C : Const) : Wants := fun V q => ∑ a ∈ V, C a q

namespace Columns
variable {n p : ℕ} {d : Frame n} {E : Panel} {C : Const} {S H : Finset ℕ}
  (A : Columns d E C p S H)

def support (x : A.tight) := (univ.filter fun i => x.val.val i ≠ 0).image A.index

lemma member (x : A.tight) (i : Fin d.a) :
    A.index i ∈ A.support x ↔ x.val.val i ≠ 0 := by
  constructor
  · intro h; obtain ⟨j,hj,e⟩ := mem_image.mp h
    exact (A.injective e) ▸ (mem_filter.mp hj).2
  · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,h⟩)

lemma support_inj : Function.Injective A.support := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  funext i
  have hx : x.val.val i ≠ 0 ↔ y.val.val i ≠ 0 := by rw [←A.member,e,A.member]
  rcases bit_zero_or_one (x.val.val i) with ex|ex <;>
    rcases bit_zero_or_one (y.val.val i) with ey|ey <;> simp_all

lemma selected (x : A.tight) : A.support x ⊆ left E S p := by
  rw [←A.rows]
  exact image_mono _ (filter_subset _ _)

lemma forced (x : A.tight) (q : ℕ) (hq : q ∈ A.support x) (hc : (E q).col p) :
    (E q).diag p = wants C (A.support x) q := by
  have hz := A.killed x q (mem_filter.mp (A.selected x hq)).1 hc
  have h : ∑ i ∈ A.support x, coeff E C p i q = A.eval q x.val.val := by
    rw [support,sum_image A.injective.injOn,sum_filter]
    change _ = ∑ i, x.val.val i * coeff E C p (A.index i) q
    refine sum_congr rfl fun i _ => ?_
    rcases bit_zero_or_one (x.val.val i) with he|he <;> simp [he]
  simp only [coeff,sum_add_distrib,sum_ite_eq',ite_eq_left hq,hz] at h
  exact ((zero_sum _ _).mp h).symm

lemma support_weight (x : A.tight) :
    weight E (wants C) S (A.support x) p = (2:ℝ)⁻¹^d.a := by
  have hS : left E S p ⊆ S := filter_subset _ _
  have hA : (left E S p).card = d.a := by
    rw [←A.rows,card_image_of_injective _ A.injective,card_univ,Fintype.card_fin]
  unfold weight
  rw [←prod_sdiff hS]
  have h1 : ∀ q ∈ S \ left E S p, factor E (wants C) (A.support x) q p = 1 := by
    intro q hq
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hq
    have hv : q ∉ A.support x := fun h => hn (A.selected x h)
    have he : ¬(E q).row p := fun h => hn (mem_filter.mpr ⟨hs,h⟩)
    rw [factor,ite_eq_right hv,skipW,ite_eq_right he]
  rw [prod_eq_one h1,one_mul,←hA,←prod_const]
  refine prod_congr rfl fun q hq => ?_
  have hr := (mem_filter.mp hq).2
  unfold factor
  split
  · next he => rw [takeW,ite_eq_left ⟨hr,A.forced x q he⟩,one_div]
  · rw [skipW,ite_eq_left hr,one_div]

#print axioms forced
#print axioms support_weight
end Columns
end
end FourSelmer.Diag

import MovingSigns
import CurveReplace
import BasisSupports

/-! The elementary Hilbert-product readings on actual W and Y
supports imply the two entries used by the arithmetic estimate. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n h b p : ℕ} {P Q : Finset ℕ} {m : List ℕ} {l k : ℤ}
  {e : Fin b ↪o Fin (n+1)} {J : Finset ℕ} {d : Frame (n+1)}
  (z : Scope P Q l k h) (hp : p ∈ P) (hm : m ∈ tuples (n+1) Q)
  (a : Aligned (width l k p) p (affineValue l k p) m d) (s : Place.Fixed)

lemma physical_ne {x : Bits (Fin b)} (hx : x ≠ 0) :
    (physical J e x).Nonempty := by
  by_contra hn
  apply hx
  funext i
  by_contra he
  exact hn ⟨_,(physical_mem i).mpr he⟩

include z hm a in
lemma w_disjoint (x : Bits (Fin d.a)) (i : Fin d.a) (hi : x i = 0) :
    point (width l k p) (affineValue l k p) m (d.left i) ∉
      wSupport (width l k p) (affineValue l k p) m d.left x := by
  have hd := pairwise_distinct z.pool.basic hm
  have hr := (a.w_sub x).trans (filter_subset _ _)
  have hl := (mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))).1
  intro he
  obtain ⟨j,hj,hh⟩ := mem_image.mp he
  have hj' := inj_entry hd (Subset.refl _) (hr hj) hl hh
  rw [hj'] at hj
  exact (physical_mem i).mp hj hi

include z hp hm a in
theorem w_read (x : Bits (Fin d.a)) (i : Fin d.a) (hx : x ≠ 0) (hi : x i = 0) :
    let t := width l k p
    let U := affineValue l k p
    let I := wSupport t U m d.left x
    let q := point t U m (d.left i)
    (Place.table z.pool s).W h I p q = Place.moving z.pool s.branch I p q * sgn (s.w I q) := by
  have hi' := a.w_sub x
  have ht := mem_filter.mp ((a.left (d.left i)).mp (Set.mem_range_self i))
  have hs := supported_on (hi'.trans (filter_subset _ _))
  exact Place.W_product z.pool s
    ⟨(physical_ne hx).image (entry m),(z.pool.in_tuple hm).restrict hs,z.left hp (positive_on hi')⟩
    hm hs (entry_in (mem_range.mp ht.1)) (w_disjoint z hm a x i hi) ht.2

include z hp hm a in
theorem y_read (x : Bits (Fin d.b)) (j : Fin d.b) (hx : x ≠ 0) {q : ℕ}
    (hq : q ∈ ySupport (width l k p) (affineValue l k p) m d.right (Pi.basisFun Bit _ j)) :
    let U := affineValue l k p
    let I := ySupport (width l k p) U m d.right x
    (Place.table z.pool s).Y h I U q =
      Place.moving z.pool s.branch I U q * sgn (s.y I q) := by
  have he := a.y_sub x
  have hs := supported_on ((completed_ok he).1.trans (filter_subset _ _))
  have ht := (completed_ok (a.y_sub (Pi.basisFun Bit _ j))).1
  have hd := pairwise_distinct z.pool.basic hm
  exact Place.Y_product z.pool s
    ⟨((physical_ne hx).mono subset_union_left).image (entry m),
      (z.pool.in_tuple hm).restrict hs,
      z.right hp rfl (positive_on (completed_ok he).1) (bits_on hd he)⟩
    hm hs (List.mem_toFinset.mp (supported_on (ht.trans (filter_subset _ _)) hq))
      (positive_on ht _ hq)

#print axioms w_read
#print axioms y_read
end
end FourSelmer.Pick

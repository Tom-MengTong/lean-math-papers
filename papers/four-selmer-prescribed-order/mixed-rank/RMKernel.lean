import RMVector
/-! Losing the pivot equations costs at most one factor of two per
pivot in the normalized left-kernel size. -/
open Finset Module FourSelmer.Replace FourSelmer.Chart FourSelmer.Flip
namespace FourSelmer.Diag.Columns
noncomputable section
open scoped Classical
variable {n p : ℕ} {d : Frame n} {E : Panel} {C : Const} {S H : Finset ℕ}
  (A : Columns d E C p S H)

lemma size : d.a ≤ d.rank + finrank F A.tight + H.card := by
  have hm : d.rank + finrank F (kernel (d:=d)) = d.a := by
    simpa only [Frame.rank,kernel,finrank_pi,Fintype.card_fin] using
      (mixed d.B).flip.finrank_range_add_finrank_ker
  have he : finrank F (LinearMap.range A.extra) + finrank F A.tight =
      finrank F (kernel (d:=d)) := A.extra.finrank_range_add_finrank_ker
  have hb : finrank F (LinearMap.range A.extra) ≤ H.card := by
    simpa only [finrank_pi,Fintype.card_coe] using
      (LinearMap.range A.extra).finrank_le
  omega

lemma supports :
    (2:ℝ)^(finrank F A.tight) * (2:ℝ)⁻¹^d.a ≤ allowance E (wants C) S p := by
  let _ := Fintype.ofFinite (↥A.tight)
  have hh : univ.image A.support ⊆ S.powerset := by
    intro V hV
    obtain ⟨x,_,rfl⟩ := mem_image.mp hV
    exact mem_powerset.mpr ((A.selected x).trans (filter_subset _ _))
  have h := sum_le_sum_of_subset_of_nonneg hh
    (fun V _ _ => weight_nn E (wants C) S V p)
  rw [sum_image A.support_inj.injOn] at h
  simp only [A.support_weight] at h
  rw [sum_const,nsmul_eq_mul,card_univ,←Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

include A in
theorem loss_bound : (2:ℝ)⁻¹^d.rank ≤ (2:ℝ)^H.card * allowance E (wants C) S p := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left A.supports (by positivity : 0 ≤ (2:ℝ)^H.card))
  have h : (2:ℝ)^d.a ≤ 2^(d.rank + finrank F A.tight + H.card) :=
    pow_le_pow_right₀ (by norm_num) A.size
  rw [pow_add,pow_add] at h
  rw [inv_pow,inv_pow]
  field_simp
  linarith

lemma rank_le (d : Frame n) : d.rank ≤ d.b := by
  have hu : finrank F (LinearMap.range (mixed d.B).flip) ≤
      finrank F (Module.Dual F (Flip.Vec d.b)) := Submodule.finrank_le _
  rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_fin] at hu
  exact hu

#print axioms loss_bound
#print axioms rank_le
end
end FourSelmer.Diag.Columns

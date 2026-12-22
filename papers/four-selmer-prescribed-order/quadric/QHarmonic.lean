import QSpace
/-! Reciprocal majorants with a cap. Each side loses one unrestricted
term and a harmonic sum. -/
open Finset Real
namespace FourSelmer.Arc
noncomputable section
open scoped Classical
variable {ι : Type} {s : Finset ι} {U V δ : ℝ} {f g : ι → ℝ}

lemma Apart.half (hs : Apart s f δ) (hd : 0 < δ) (hu : 0 ≤ U) (_hv : 0 ≤ V)
    (hp : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ U ∧ g i * f i ≤ V) :
    ∑ i ∈ s, g i ≤ U + V / δ * har (s.card - 1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨i,hi,h⟩ := exists_max_image s f hn
      let t := s.erase i
      have ht : t ⊆ s := erase_subset _ _
      have hc : s.card = t.card+1 := (card_erase_add_one hi).symm
      have he := ih t (erase_ssubset hi) (hs.sub ht) (fun k hk => hp k (ht hk))
        (fun k hk => hg k (ht hk))
      rw [←sum_erase_add _ _ hi,hc,Nat.add_sub_cancel]
      change (∑ j ∈ t, g j) + g i ≤ _
      by_cases ht' : t.Nonempty
      · have hy := hs.max hp i hi h
        rw [hc,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hy
        have hl : (t.card:ℝ)*δ ≤ f i := by linarith
        have hb : g i * (t.card * δ) ≤ V :=
          (mul_le_mul_of_nonneg_left hl (hg i hi).1).trans (hg i hi).2.2
        have ht0 := card_pos.mpr ht'
        have ht1 : 0 < (t.card:ℝ) := by exact_mod_cast ht0
        have hj : g i ≤ V / δ * (t.card:ℝ)⁻¹ := by
          rw [←div_eq_mul_inv,le_div_iff₀ ht1,le_div_iff₀ hd,mul_assoc]
          exact hb
        have hh : har t.card = har (t.card - 1) + (t.card:ℝ)⁻¹ := by
          let u := t.card - 1
          have hx : t.card = u + 1 := (Nat.sub_add_cancel ht0).symm
          conv_lhs => rw [hx,har,sum_range_succ]
          rw [show (t.card:ℝ) = (u:ℝ)+1 by exact_mod_cast hx]
          rfl
        rw [hh,mul_add,←add_assoc]
        exact add_le_add he hj
      · rw [not_nonempty_iff_eq_empty.mp ht',sum_empty,zero_add,card_empty]
        simpa [har] using (hg i hi).2.1
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simpa [har] using hu

theorem Apart.bound {N : ℕ} (hs : Apart s f δ) (hd : 0 < δ) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hn : s.card ≤ N)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ U ∧ g i * |f i| ≤ V) :
    ∑ i ∈ s, g i ≤ 2*U + 2*(V/δ)*har N := by
  have part {t : Finset ι} (ht : t ⊆ s) (v : ι → ℝ) (hv' : Apart t v δ)
      (he : ∀ i ∈ t, v i = |f i|) : ∑ i ∈ t, g i ≤ U + V / δ * har N := by
    refine (hv'.half (g:=g) hd hu hv (fun i hi => by rw [he i hi]; positivity)
      (fun i hi => by rw [he i hi]; exact hg _ (ht hi))).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (har_inc ((Nat.sub_le _ _).trans ((card_le_card ht).trans hn))) (by positivity))
  rw [←sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i)]
  have ha := part (filter_subset (fun i => 0 ≤ f i) s) f (hs.sub (filter_subset _ _))
    (fun _ hi => (abs_of_nonneg (mem_filter.mp hi).2).symm)
  have hb := part (filter_subset (fun i => ¬0 ≤ f i) s) (fun i => -f i)
    (by
      intro i hi j hj h
      rw [neg_sub_neg,abs_sub_comm]
      exact hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 h)
    (fun _ hi => (abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)).symm)
  linarith

#print axioms Apart.bound
end
end FourSelmer.Arc

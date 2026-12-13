import PrimeGaps07998.LineSlope

/-! Each nonempty pair of cut indices is a single closed lattice
segment. Both level tails and all isolated points are included. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Osc

variable {s : Line} {T B S C c p l u : ℝ} {a b i k : ℤ} {r : ℕ × ℕ}

def bill (C B S : ℝ) := 33*(16*C)^3*budget B S

theorem Region.slice_geometry (h : s.Region T B S C c a b) (d : Layer S C c p l u)
    (hik : i ≤ k) (hi : i ∈ s.slice T l u a b r) (hk : k ∈ s.slice T l u a b r) :
    (∀ x ∈ Set.Icc (i:ℝ) k, |s.coeff T x| ∈ Set.Ioc l u) ∧
    (k:ℝ)-i ≤ 16*C*p^4*T := by
  have h₁ := slice_mem hi
  have h₂ := slice_mem hk
  have sub : Set.Icc (i:ℝ) k ⊆ Set.Icc (a:ℝ) b :=
    Set.Icc_subset_Icc (Int.cast_le.mpr h₁.1.1) (Int.cast_le.mpr h₂.1.2)
  have good : ∀ x ∈ Set.Icc (i:ℝ) k, s.Good T 2 c x :=
    fun x hx => h.good x (sub hx)
  have he := slice_parts hi hk
  have lower := fun x (hx : x ∈ Set.Icc (i:ℝ) k) => keep_lower h.pos h.lower
    h.transverse d.upper good h₁.2.1 h₂.2.1 he.1 hx
  have hc := h.bound
  have hp := d.pos
  have ht := h.pos
  rcases d.cap with hu|⟨hp',hu⟩
  · have he' := hu.trans (mul_le_of_le_one_right h.lower.le (pow_le_one₀ hp.le d.small))
    have hlen := part_length h.pos h.lower h.transverse he' (Int.cast_le.mpr hik)
      good h₁.2.2 he.2
    refine ⟨fun x hx => ⟨lower x hx,
      keep_upper h.pos h.lower h.transverse he' good h₁.2.2 he.2 hx⟩,hlen.trans ?_⟩
    calc
      _ ≤ 2*(c*p^4)*T/c := by have h0 := h.lower; gcongr
      _ = 2*p^4*T := by have h0 := h.lower; field_simp
      _ ≤ _ := by gcongr;linarith
  · refine ⟨fun x hx => ⟨lower x hx,(h.coeff x (sub hx)).trans_eq hu.symm⟩,?_⟩
    rw [hp',one_pow,mul_one]
    have hi' : (a:ℝ) ≤ i := Int.cast_le.mpr h₁.1.1
    have hk' : (k:ℝ) ≤ b := Int.cast_le.mpr h₂.1.2
    linarith only [h.width,hi',hk',show 0 ≤ C*T by positivity]

theorem Region.slice_bound (h : s.Region T B S C c a b) (d : Layer S C c p l u)
    (r : ℕ × ℕ) :
    ‖∑ z ∈ s.slice T l u a b r, e (s.phase z)‖ ≤ p * bill C B S := by
  let U := s.slice T l u a b r
  rcases U.eq_empty_or_nonempty with hem|hm
  · have hb := h.large
    have hs := h.size
    have hc := h.bound
    have hp := d.pos
    rw [show s.slice T l u a b r = ∅ from hem,Finset.sum_empty,norm_zero]
    unfold bill budget
    positivity
  let i := U.min' hm
  let k := U.max' hm
  have hi : i ∈ s.slice T l u a b r := U.min'_mem hm
  have hk : k ∈ s.slice T l u a b r := U.max'_mem hm
  have hik : i ≤ k := U.min'_le _ hk
  obtain ⟨h₁,h₂⟩ := h.slice_geometry d hik hi hk
  have eq : s.slice T l u a b r = Finset.Icc i k := Finset.Subset.antisymm
    (fun z hz => Finset.mem_Icc.mpr ⟨U.min'_le _ hz,U.le_max' _ hz⟩)
    (full_slice hi hk h₁)
  rw [eq]
  exact (h.slice_third d hik (slice_mem hi).1.1 (slice_mem hk).1.2 h₁ h₂).trans_eq
    (by unfold bill; ring)

theorem Region.band_bound (h : s.Region T B S C c a b) (d : Layer S C c p l u) :
    ‖∑ z ∈ s.band T l u a b, e (s.phase z)‖ ≤ 361 * p * bill C B S := by
  let J := Finset.range 19 ×ˢ Finset.range 19
  have hm : ∀ z ∈ s.band T l u a b, s.label T l u z ∈ J := fun z _ =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (s.part_le T l z)),
      Finset.mem_range.mpr (Nat.lt_succ_of_le (s.part_le T u z))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ J, p * bill C B S := Finset.sum_le_sum (fun r _ => h.slice_bound d r)
    _ = _ := by simp [J,Finset.card_product]; ring

end PrimeGaps.Lines.Line

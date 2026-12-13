import PrimeGaps07998.Orbit

/-! The cut determinant strip on a single occupied line is an entire
closed interval of integral parameters. No interpolation of a floor or
a membership condition is used. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Lines Finset

structure Fits (s : Line) (a b : ℕ) (D t : ℝ) : Prop where
  m : s.m.eval t ∈ Set.Icc (a:ℝ) b
  n : s.m'.eval t ∈ Set.Icc (a:ℝ) b
  d : s.d.eval t ∈ Set.Ico D (2*D)

theorem Fits.inside {s : Line} {a b : ℕ} {D x t : ℝ}
    (h : Fits s a b D 0) (g : Fits s a b D x) (ht : t ∈ Set.Icc 0 x) : Fits s a b D t := by
  refine ⟨?_,?_,?_⟩
  · rcases affine_between s.m ht with he|he <;>
      constructor <;> linarith only [he,h.m.1,h.m.2,g.m.1,g.m.2]
  · rcases affine_between s.m' ht with he|he <;>
      constructor <;> linarith only [he,h.n.1,h.n.2,g.n.1,g.n.2]
  · rcases affine_between s.d ht with he|he <;>
      constructor <;> linarith only [he,h.d.1,h.d.2,g.d.1,g.d.2]

theorem Fits.piece {s : Line} {a b : ℕ} {N D t : ℝ}
    (h : Fits s a b D t) (ha : N ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*N) : s.Piece N D t :=
  ⟨⟨ha.trans h.m.1,h.m.2.trans hb⟩,⟨ha.trans h.n.1,h.n.2.trans hb⟩,h.d.1,h.d.2.le⟩

namespace Direction
variable {N K D j i : ℝ} {p q : Point} {a b : ℕ} {t : ℤ} (d : Direction N K D j i)

theorem fits_iff (C : ℝ) (ht : d.through p q t) :
    Fits (d.line p C) a b D t ↔ q ∈ strip j i D a b := by
  obtain ⟨h₁,h₂,h₃⟩ := d.evaluate C ht
  rw [strip_mem]
  constructor
  · intro h
    have hh := h.m
    have he := h.n
    have hf := h.d
    rw [h₁,Set.mem_Icc] at hh
    rw [h₂,Set.mem_Icc] at he
    rw [h₃,Set.mem_Ico] at hf
    exact ⟨by exact_mod_cast hh,by exact_mod_cast he,hf⟩
  · rintro ⟨hm,hn,hd⟩
    refine ⟨?_,?_,?_⟩
    · rw [h₁,Set.mem_Icc];exact_mod_cast hm
    · rw [h₂,Set.mem_Icc];exact_mod_cast hn
    · rw [h₃];exact hd

theorem trace (C : ℝ) (hp : p ∈ strip j i D a b) (hq : q ∈ strip j i D a b)
    (ht : d.through p q t) :
    ∀ x ∈ Set.Icc 0 (t:ℝ), Fits (d.line p C) a b D x := by
  have h₀ : Fits (d.line p C) a b D 0 := by
    simpa only [Int.cast_zero] using (d.fits_iff C
      (show d.through p p 0 by simp [through])).mpr hp
  exact fun x hx => h₀.inside ((d.fits_iff C ht).mpr hq) hx

theorem full (C : ℝ) (h : Fits (d.line p C) a b D t) :
    d.through p (d.along p t) t ∧ d.along p t ∈ strip j i D a b := by
  have he := d.inside_step C ((Nat.cast_nonneg _).trans h.m.1) ((Nat.cast_nonneg _).trans h.n.1)
  exact ⟨he,(d.fits_iff C he).mp h⟩

def fiber (a b : ℕ) (z : ℤ) := (strip j i D a b).filter fun p => d.key p = z

theorem limits (C : ℝ) (z : ℤ) (hz : z ∈ (strip j i D a b).image d.key) :
    ∃ p : Point, ∃ t : ℤ, p ∈ d.fiber a b z ∧ 0 ≤ t ∧
      (∀ x ∈ Set.Icc 0 (t:ℝ), Fits (d.line p C) a b D x) ∧
      (∀ y ∈ d.fiber a b z, ∃ u ∈ Icc (0:ℤ) t, d.through p y u) := by
  have hne : (d.fiber a b z).Nonempty := by
    obtain ⟨p,hp,e⟩ := mem_image.mp hz
    exact ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
  obtain ⟨p,hp,hmin⟩ := exists_min_image _ Prod.fst hne
  obtain ⟨q,hq,hmax⟩ := exists_max_image _ Prod.fst hne
  obtain ⟨hp₁,hp₂⟩ := mem_filter.mp hp
  obtain ⟨hq₁,hq₂⟩ := mem_filter.mp hq
  obtain ⟨t,ht⟩ := d.covers (hq₂.trans hp₂.symm)
  have he := ht.1
  have hu := d.up
  have ht₀ : 0 ≤ t := by
    have hle := hmin q hq
    by_contra! h
    have hm := mul_neg_of_pos_of_neg hu h
    omega
  refine ⟨p,t,hp,ht₀,d.trace C hp₁ hq₁ ht,?_⟩
  intro y hy
  obtain ⟨u,hw⟩ := d.covers ((mem_filter.mp hy).2.trans hp₂.symm)
  refine ⟨u,mem_Icc.mpr ?_,hw⟩
  have hf := hw.1
  have hl := hmin y hy
  have hr := hmax y hy
  constructor
  · by_contra! h;have := mul_neg_of_pos_of_neg hu h;omega
  · exact (mul_le_mul_iff_of_pos_left hu).mp (by omega)

end Direction
end PrimeGaps.Strips

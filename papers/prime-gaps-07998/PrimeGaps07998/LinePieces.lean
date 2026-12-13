import PrimeGaps07998.Determinant

/-! The same pair of cut indices describes a genuine interval inside
a band. Equality at a cut is assigned to one piece only. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Lines.Line
open Set

variable {s : Line} {T R c x y z l u : ℝ}

theorem part_mono (s : Line) (T l : ℝ) (hx : x ≤ y) : s.part T l x ≤ s.part T l y :=
  by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv,hv'⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hv,hv'.trans_le hx⟩

theorem between_parts (hz : z ∈ Icc x y) (h : s.part T l x = s.part T l y) :
    s.part T l z = s.part T l x :=
  le_antisymm ((s.part_mono T l hz.2).trans_eq h.symm) (s.part_mono T l hz.1)

theorem keep_lower (ht : 0 < T) (hc : 0 < c) (hw : Transverse R c) (hl : l ≤ c)
    (hgood : ∀ t ∈ Icc x y, s.Good T R c t) (hx : l < |s.coeff T x|)
    (hy : l < |s.coeff T y|) (he : s.part T l x = s.part T l y) (hz : z ∈ Icc x y) :
    l < |s.coeff T z| := by
  by_contra! hbad
  have hz' : z < y := hz.2.lt_of_ne (by rintro rfl; exact hy.not_ge hbad)
  have hcont : ContinuousOn (fun t => |s.coeff T t|) (Icc x z) :=
    fun t hm => ((hgood t ⟨hm.1,hm.2.trans hz.2⟩).1.continuousAt ht).abs.continuousWithinAt
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc' hz.1 hcont
    (show l ∈ Icc |s.coeff T z| |s.coeff T x| from ⟨hbad,hx.le⟩)
  have hvy := hv.2.trans_lt hz'
  have hcut := (hgood v ⟨hv.1,hvy.le⟩).at_cut ht hc hw hl heq
  exact (split_at hcut hv.1 hvy).ne he

theorem keep_upper (ht : 0 < T) (hc : 0 < c) (hw : Transverse R c) (hu : u ≤ c)
    (hgood : ∀ t ∈ Icc x y, s.Good T R c t) (hx : |s.coeff T x| ≤ u)
    (he : s.part T u x = s.part T u y) (hz : z ∈ Icc x y) : |s.coeff T z| ≤ u := by
  by_contra! hbad
  have hcont : ContinuousOn (fun t => |s.coeff T t|) (Icc x z) :=
    fun t hm => ((hgood t ⟨hm.1,hm.2.trans hz.2⟩).1.continuousAt ht).abs.continuousWithinAt
  obtain ⟨v,hv,heq⟩ := intermediate_value_Ico hz.1 hcont
    (show u ∈ Ico |s.coeff T x| |s.coeff T z| from ⟨hx,hbad⟩)
  have hvy := hv.2.trans_le hz.2
  have hcut := (hgood v ⟨hv.1,hvy.le⟩).at_cut ht hc hw hu heq
  exact (split_at hcut hv.1 hvy).ne he

theorem one_sign (ht : 0 < T) (hgood : ∀ t ∈ Icc x y, s.regularAt t)
    (hsmall : ∀ t ∈ Icc x y, 0 < |s.coeff T t|) :
    (∀ t ∈ Icc x y, 0 ≤ s.coeff T t) ∨ (∀ t ∈ Icc x y, s.coeff T t ≤ 0) := by
  by_contra! h
  obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := h
  have hcont : ContinuousOn (s.coeff T) (Icc x y) :=
    fun t hm => ((hgood t hm).continuousAt ht).continuousWithinAt
  obtain ⟨v,hv,he⟩ := isPreconnected_Icc.intermediate_value hp hq hcont
    (show (0:ℝ) ∈ Icc (s.coeff T p) (s.coeff T q) from ⟨hp'.le,hq'.le⟩)
  exact (abs_pos.mp (hsmall v hv)) he

def band (s : Line) (T l u : ℝ) (a b : ℤ) :=
  (Finset.Icc a b).filter fun z : ℤ => |s.coeff T z| ∈ Ioc l u

def label (s : Line) (T l u : ℝ) (z : ℤ) := (s.part T l z,s.part T u z)

def slice (s : Line) (T l u : ℝ) (a b : ℤ) (r : ℕ × ℕ) :=
  (s.band T l u a b).filter fun z => s.label T l u z = r

theorem slice_parts {a b i k : ℤ} {r : ℕ × ℕ}
    (hi : i ∈ s.slice T l u a b r) (hk : k ∈ s.slice T l u a b r) :
    s.part T l i = s.part T l k ∧ s.part T u i = s.part T u k := by
  have h := (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm
  exact Prod.mk.inj h

theorem slice_mem {a b i : ℤ} {r : ℕ × ℕ} (hi : i ∈ s.slice T l u a b r) :
    (a ≤ i ∧ i ≤ b) ∧ |s.coeff T i| ∈ Ioc l u :=
  ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1,
    (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2⟩

theorem full_slice {a b i k : ℤ} {r : ℕ × ℕ}
    (hi : i ∈ s.slice T l u a b r) (hk : k ∈ s.slice T l u a b r)
    (hh : ∀ t ∈ Icc (i:ℝ) k, |s.coeff T t| ∈ Ioc l u) :
    Finset.Icc i k ⊆ s.slice T l u a b r := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hz
  have hm : (z:ℝ) ∈ Icc (i:ℝ) k := ⟨Int.cast_le.mpr h₁,Int.cast_le.mpr h₂⟩
  have he := slice_parts hi hk
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(slice_mem hi).1.1.trans h₁,h₂.trans (slice_mem hk).1.2⟩,hh z hm⟩,?_⟩
  unfold label
  rw [between_parts hm he.1,between_parts hm he.2]
  exact (Finset.mem_filter.mp hi).2

end PrimeGaps.Lines.Line

import PrimeGaps07998.LevelRoots
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Int.Interval

/-!
# Counting the small third-derivative level including one-point pieces

Sort by the number of cuts strictly to the left. The half-open convention
keeps points at cuts without charging a copy in each neighbouring piece.
-/
noncomputable section
namespace PrimeGaps.Lines.Line
open Set

def part (s : Line) (T ℓ x : ℝ) :=
  ((s.cuts T ℓ).filter (· < x)).card

theorem part_le (s : Line) (T ℓ x : ℝ) : s.part T ℓ x ≤ 18 :=
  (Finset.card_filter_le _ _).trans (s.cuts_card T ℓ)

variable {s : Line} {T R c ℓ x y : ℝ}

theorem split_at {u : ℝ} (hu : u ∈ s.cuts T ℓ) (hxu : x ≤ u) (huy : u < y) :
    s.part T ℓ x < s.part T ℓ y := by
  apply Finset.card_lt_card
  constructor
  · intro z hz
    have h := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨h.1, h.2.trans (hxu.trans_lt huy)⟩
  · intro h
    exact (not_lt_of_ge hxu) (Finset.mem_filter.mp
      (h (Finset.mem_filter.mpr ⟨hu,huy⟩))).2

theorem part_length (ht : 0 < T) (hc₀ : 0 < c) (hc : Transverse R c) (hl : ℓ ≤ c)
    (hxy : x ≤ y) (hg : ∀ t ∈ Icc x y, s.Good T R c t)
    (hx : |s.coeff T x| ≤ ℓ) (he : s.part T ℓ x = s.part T ℓ y) :
    y - x ≤ 2*ℓ*T/c := by
  apply short_length ht hc₀ hc hl hxy hg
  intro z hz
  by_contra! hbad
  have hcont : ContinuousOn (fun t => |s.coeff T t|) (Icc x z) :=
    fun t hmem => ((hg t ⟨hmem.1,hmem.2.trans hz.2⟩).1.continuousAt ht).abs.continuousWithinAt
  obtain ⟨u,hu,heq⟩ := intermediate_value_Ico hz.1 hcont (show ℓ ∈
    Ico |s.coeff T x| |s.coeff T z| from ⟨hx,hbad⟩)
  have hy := hu.2.trans_le hz.2
  have hcut := (hg u ⟨hu.1,hy.le⟩).at_cut ht hc₀ hc hl heq
  exact (split_at hcut hu.1 hy).ne he

theorem integer_diameter (U : Finset ℤ) {w : ℝ} (hw : 0 ≤ w)
    (hd : ∀ x ∈ U, ∀ y ∈ U, x ≤ y → (y : ℝ) - x ≤ w) :
    (U.card : ℝ) ≤ w + 1 := by
  rcases U.eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero]
    linarith
  let x := U.min' he
  let y := U.max' he
  have hx : x ∈ U := U.min'_mem he
  have hy : y ∈ U := U.max'_mem he
  have hb : U ⊆ Finset.Icc x y := fun z hz =>
    Finset.mem_Icc.mpr ⟨U.min'_le z hz,U.le_max' z hz⟩
  have hxy : x ≤ y := U.min'_le y hy
  have h1 := Finset.card_le_card hb
  rw [Int.card_Icc] at h1
  have h2 := (Int.ofNat_le.mpr h1).trans_eq (Int.toNat_of_nonneg (by omega))
  have h3 : (U.card : ℝ) ≤ (y : ℝ) + 1 - x := by exact_mod_cast h2
  linarith [hd x hx y hy hxy]

/-- The +19 pays for all possible short pieces, including isolated points. -/
theorem sublevel_count {a b : ℝ} (ht : 0 < T) (hc₀ : 0 < c) (hc : Transverse R c)
    (hl₀ : 0 ≤ ℓ) (hl : ℓ ≤ c) (hg : ∀ t ∈ Icc a b, s.Good T R c t)
    (U : Finset ℤ) (hU : ∀ z ∈ U, (z : ℝ) ∈ Icc a b ∧ |s.coeff T z| ≤ ℓ) :
    (U.card : ℝ) ≤ 19 * (2*ℓ*T/c + 1) := by
  let f : ℤ → ℕ := fun z => s.part T ℓ z
  have hm : MapsTo f (U : Set ℤ) (Finset.range 19 : Set ℕ) :=
    fun z _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (s.part_le T ℓ z))
  rw [Finset.card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range 19, (2*ℓ*T/c + 1) := by
      refine Finset.sum_le_sum fun i _ => integer_diameter _ (by positivity) ?_
      intro z hz w hw hzw
      obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
      obtain ⟨hw,hw'⟩ := Finset.mem_filter.mp hw
      apply part_length ht hc₀ hc hl (by exact_mod_cast hzw : (z : ℝ) ≤ w) _
        (hU z hz).2 (hz'.trans hw'.symm)
      exact fun t ht' => hg t ⟨(hU z hz).1.1.trans ht'.1,ht'.2.trans (hU w hw).1.2⟩
    _ = _ := by simp; ring

/-- No line, determinant sign, level or scale has been chosen when c is
fixed. The original normalized third derivative is used at integer points. -/
theorem uniform_count (R : ℝ) : ∃ c : ℝ, 0 < c ∧
    ∀ (s : Line) (T a b ℓ : ℝ), 0 < s.C → 0 < T → 0 ≤ ℓ → ℓ ≤ c →
    (∀ t ∈ Icc a b, s.Good T R c t) →
    ∀ U : Finset ℤ, (∀ z ∈ U, (z : ℝ) ∈ Icc a b ∧
        |T^3 * iteratedDeriv 3 s.phase z / s.phase z| ≤ ℓ) →
    (U.card : ℝ) ≤ 19 * (2*ℓ*T/c + 1) := by
  obtain ⟨c,hc,hu⟩ := transverse R
  refine ⟨c,hc,?_⟩
  intro s T a b ℓ hk ht hl he hg U hU
  refine sublevel_count ht hc hu hl he hg U ?_
  intro z hz
  obtain ⟨hi,hu⟩ := hU z hz
  rw [(hg _ hi).1.normalization ht hk] at hu
  exact ⟨hi,hu⟩

end PrimeGaps.Lines.Line

import PrimeGaps07998.ShortCount

/-!
# Checking the hypotheses of the uniform count on determinant pieces

All parameters are real upper/lower cutoffs. The relation with j' is
encoded by the two affine determinant identities, with either sign.
Only D/(KN) is small. No assumption on D/N is made.
-/
noncomputable section
namespace PrimeGaps.Lines.Line
open Set

structure Block (s : Line) (T K N D j j' σ : ℝ) : Prop where
  hT : 0 < T
  hK : 0 < K
  hN : 0 < N
  hD : 0 < D
  hj : K ≤ j
  sign : |σ| = 1
  step : j * s.m'.step - j' * s.m.step = σ * s.d.step
  offset : j * s.m'.offset - j' * s.m.offset = σ * s.d.offset
  first : T * |s.m.step| ≤ N
  second : T * |s.d.step| ≤ D
  tight : T * |s.m.step| = N ∨ T * |s.d.step| = D

def Piece (s : Line) (N D x : ℝ) : Prop :=
  s.m.eval x ∈ Icc N (2*N) ∧ s.m'.eval x ∈ Icc N (2*N) ∧ s.d.eval x ∈ Icc D (2*D)

variable {s : Line} {T K N D j j' σ x c : ℝ}

theorem Block.position (h : s.Block T K N D j j' σ) (x : ℝ) :
    j * s.m'.eval x - j' * s.m.eval x = σ * s.d.eval x := by
  unfold Aff.eval
  linear_combination h.offset + x * h.step

theorem Block.separation (h : s.Block T K N D j j' σ) (u : s.Piece N D x) :
    |s.m.rate T x - s.m'.rate T x| ≤ 4 * D / (K * N) := by
  have ht := h.hT
  have hk := h.hK
  have hn := h.hN
  have hd := h.hD
  have hj := hk.trans_le h.hj
  have hm := hn.trans_le u.1.1
  have hm' := hn.trans_le u.2.1.1
  have hD := hd.trans_le u.2.2.1
  have e : s.m.rate T x - s.m'.rate T x =
      (T * s.m.step * s.d.eval x - T * s.d.step * s.m.eval x) * σ /
      (j * s.m.eval x * s.m'.eval x) := by
    unfold Aff.rate
    field_simp
    linear_combination s.m.step * (h.position x) - s.m.eval x * h.step
  rw [e,abs_div,abs_of_pos (by positivity : 0 < j * s.m.eval x * s.m'.eval x),abs_mul,
    h.sign,mul_one]
  have he := abs_sub (T*s.m.step*s.d.eval x) (T*s.d.step*s.m.eval x)
  rw [abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hD,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hm] at he
  have hu : |T * s.m.step * s.d.eval x - T * s.d.step * s.m.eval x| ≤ 4 * N * D := by
    have h1 := mul_le_mul h.first u.2.2.2 hD.le hn.le
    have h2 := mul_le_mul h.second u.1.2 hm.le hd.le
    linarith
  have hlo : K * N * N ≤ j * s.m.eval x * s.m'.eval x :=
    mul_le_mul (mul_le_mul h.hj u.1.1 hn.le hj.le) u.2.1.1 hn.le (by positivity)
  calc
    _ ≤ 4*N*D / (K*N*N) := div_le_div₀ (by positivity) hu (by positivity) hlo
    _ = _ := by field_simp

theorem Block.good (h : s.Block T K N D j j' σ) (u : s.Piece N D x)
    (hmul : 4 * D / (K * N) ≤ c) (hc : c ≤ 1) : s.Good T 2 c x := by
  have ht := h.hT
  have hm := h.hN.trans_le u.1.1
  have hm' := h.hN.trans_le u.2.1.1
  have hd := h.hD.trans_le u.2.2.1
  have h₀ := (h.separation u).trans hmul
  have ha : |s.m.rate T x| ≤ 1 := by
    rw [Aff.rate, abs_div,abs_mul,abs_of_pos ht,abs_of_pos hm,div_le_iff₀ hm,one_mul]
    exact h.first.trans u.1.1
  have hv : |s.d.rate T x| ≤ 1 := by
    rw [Aff.rate, abs_div,abs_mul,abs_of_pos ht,abs_of_pos hd,div_le_iff₀ hd,one_mul]
    exact h.second.trans u.2.2.1
  have hb : |s.m'.rate T x| ≤ 2 := by
    obtain ⟨hl,hr⟩ := abs_le.mp h₀
    obtain ⟨hl',hr'⟩ := abs_le.mp ha
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨⟨hm,hm',hd⟩,⟨⟨abs_le.mp (ha.trans (by norm_num : (1:ℝ) ≤ 2)),
    abs_le.mp hb,abs_le.mp (hv.trans (by norm_num : (1:ℝ) ≤ 2))⟩,?_⟩,h₀⟩
  change 1/2 ≤ max |s.m.rate T x| |s.d.rate T x|
  rcases h.tight with he|he
  · apply le_max_of_le_left
    rw [Aff.rate,abs_div,abs_mul,abs_of_pos ht,abs_of_pos hm,he,le_div_iff₀ hm]
    linarith [u.1.2]
  · apply le_max_of_le_right
    rw [Aff.rate,abs_div,abs_mul,abs_of_pos ht,abs_of_pos hd,he,le_div_iff₀ hd]
    linarith [u.2.2.2]

/-- Everything fixed before selecting a frequency pair. The scale T
can depend on the pair, and the sign can be positive or negative. -/
theorem determinant_count : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (s : Line) (T K N D j j' σ a b ℓ : ℝ),
    s.Block T K N D j j' σ → 0 < s.C → 4 * D / (K*N) ≤ c →
    0 ≤ ℓ → ℓ ≤ c → (∀ t ∈ Icc a b, s.Piece N D t) →
    ∀ U : Finset ℤ, (∀ z ∈ U, (z : ℝ) ∈ Icc a b ∧
        |T^3 * iteratedDeriv 3 s.phase z / s.phase z| ≤ ℓ) →
    (U.card : ℝ) ≤ 19 * (2*ℓ*T/c + 1) := by
  obtain ⟨c,hc,hb⟩ := uniform_count 2
  refine ⟨min c 1,lt_min hc zero_lt_one,min_le_right _ _,?_⟩
  intro s T K N D j j' σ a b ℓ he hs hw hl he' hg U hu
  have hgood : ∀ t ∈ Icc a b, s.Good T 2 c t := by
    intro t ht
    obtain ⟨h1,h2,h3⟩ := he.good (hg t ht) hw (min_le_right _ _)
    exact ⟨h1,h2,h3.trans (min_le_left _ _)⟩
  refine (hb s T a b ℓ hs he.hT hl (he'.trans (min_le_left _ _)) hgood U hu).trans ?_
  have ht := he.hT
  gcongr
  exact min_le_left _ _

end PrimeGaps.Lines.Line

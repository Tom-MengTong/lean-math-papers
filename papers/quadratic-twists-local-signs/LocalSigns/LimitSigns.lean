import LocalSigns.Stage5
import LocalSigns.Lemma62
import LocalSigns.NewCoordOsc

set_option autoImplicit false

/-!
# A finite collection of tests for all directions

Compactness of the unit sphere permits a finite family of tests in the
limit argument of Section 7.
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace LimitSigns

/-! ### The family -/

/-- The fixed tests: for `p = (n, t')` and `a = n + 1`, the translate `v ↦ a ψ(a (t' - v))` if
`[t' - 1/a, t' + 1/a] ⊂ (α, β)`, and `0` otherwise. -/
def famTest (ψ : ℝ → ℝ) (α β : ℚ) (p : ℕ × ℚ) : ℝ → ℝ :=
  if (α : ℝ) < (p.2 : ℝ) - 1 / ((p.1 : ℝ) + 1) ∧ (p.2 : ℝ) + 1 / ((p.1 : ℝ) + 1) < (β : ℝ) then
    fun v : ℝ => ((p.1 : ℝ) + 1) * ψ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) - v))
  else fun _ : ℝ => 0

theorem isTest_famTest {ψ : ℝ → ℝ} (hψ : IsTest ψ) (α β : ℚ) (p : ℕ × ℚ) :
    IsTest (famTest ψ α β p) := by
  unfold famTest
  split_ifs
  · have ha : ((p.1 : ℝ) + 1) ≠ 0 := by positivity
    exact (testClosure _ (NewCoordOsc.isTest_dilate hψ ha)).2.2.1 (p.2 : ℝ)
  · exact ⟨contDiff_const, HasCompactSupport.zero⟩

theorem famTest_nonneg {ψ : ℝ → ℝ} (hψ0 : ∀ v : ℝ, 0 ≤ ψ v) (α β : ℚ) (p : ℕ × ℚ) (v : ℝ) :
    0 ≤ famTest ψ α β p v := by
  unfold famTest
  split_ifs
  · exact mul_nonneg (by positivity) (hψ0 _)
  · exact le_rfl

theorem tsupport_famTest {ψ : ℝ → ℝ} (hψs : ∀ s : ℝ, ψ s ≠ 0 → |s| < 1) (α β : ℚ)
    (p : ℕ × ℚ) : tsupport (famTest ψ α β p) ⊆ Ioo (α : ℝ) β := by
  unfold famTest
  split_ifs with hc
  · have ha : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
    have hsub : tsupport (fun v : ℝ => ((p.1 : ℝ) + 1) * ψ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) - v))) ⊆
        Icc ((p.2 : ℝ) - 1 / ((p.1 : ℝ) + 1)) ((p.2 : ℝ) + 1 / ((p.1 : ℝ) + 1)) := by
      refine closure_minimal (fun (v : ℝ) (hv : ((p.1 : ℝ) + 1) *
          ψ (((p.1 : ℝ) + 1) * ((p.2 : ℝ) - v)) ≠ 0) => ?_) isClosed_Icc
      have h1 := hψs _ (right_ne_zero_of_mul hv)
      rw [abs_mul, abs_of_pos ha, ← lt_div_iff₀' ha, abs_lt] at h1
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    exact hsub.trans (Icc_subset_Ioo hc.1 hc.2)
  · rw [show (fun _ : ℝ => (0 : ℝ)) = 0 from rfl, tsupport_zero]
    exact empty_subset _

/-! ### Continuity in the direction, and the unit sphere -/

/-- `c ↦ ⟨Y_c, φ⟩` is continuous (no admissibility needed). -/
theorem continuous_dirPair {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (F : Fin m → ℂ → ℂ) (φ : ℝ → ℝ) :
    Continuous (fun c : (j : Fin m) → Fin (r j) → ℂ => dirPair r θ F c φ) := by
  unfold dirPair
  refine continuous_finsetSum _ fun (j : Fin m) _ => continuous_finsetSum _
    fun (l : Fin (r j)) _ => ?_
  have hc : Continuous (fun c : (j : Fin m) → Fin (r j) → ℂ => c j l) :=
    (continuous_apply l).comp (continuous_apply j)
  exact Complex.continuous_re.comp (hc.mul continuous_const)

/-- `t ↦ ⟨Y_c, ψ(t - ·)⟩` is continuous. -/
theorem continuous_dirPair_translate {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ)
    (F : Fin m → ℂ → ℂ)
    (hF : ∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z))
    (c : (j : Fin m) → Fin (r j) → ℂ) {ψ : ℝ → ℝ} (hψ : IsTest ψ) :
    Continuous (fun t : ℝ => dirPair r θ F c (fun v : ℝ => ψ (t - v))) := by
  unfold dirPair
  refine continuous_finsetSum _ fun (j : Fin m) _ => continuous_finsetSum _
    fun (l : Fin (r j)) _ => ?_
  exact Complex.continuous_re.comp
    (continuous_const.mul (NewCoordOsc.continuous_lapPair_translate (hF j l) hψ))

/-- The unit sphere of `coeffSpace` (sup norm) is compact. -/
theorem sphere_compact {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ) :
    IsCompact {c : (j : Fin m) → Fin (r j) → ℂ | c ∈ coeffSpace isReal r ∧ ‖c‖ = 1} := by
  have h1 : IsCompact (Metric.sphere (0 : (j : Fin m) → Fin (r j) → ℂ) 1) := isCompact_sphere 0 1
  have h2 : IsClosed ((coeffSpace isReal r : Submodule ℝ ((j : Fin m) → Fin (r j) → ℂ)) :
      Set ((j : Fin m) → Fin (r j) → ℂ)) := Submodule.isClosed_of_finiteDimensional _
  convert h1.inter_left h2 using 1
  ext (c : (j : Fin m) → Fin (r j) → ℂ)
  simp

/-! ### Density -/

/-- **`FixedTestsDense`.** A strict sign `σ ⟨Y_c, φ⟩ > 0` on a nonnegative test supported in
`(α, β)` is already attained on a member of the fixed family. -/
theorem fixedTestsDense {ψ : ℝ → ℝ} (hψ : IsTest ψ) (hψ1 : (∫ v : ℝ, ψ v) = 1)
    {m : ℕ} (r : Fin m → ℕ) (θ : (j : Fin m) → Fin (r j) → ℝ) (F : Fin m → ℂ → ℂ)
    (hF : ∀ (j : Fin m) (l : Fin (r j)), LaplaceAdmissible (fun z : ℂ => z ^ (θ j l : ℂ) * F j z))
    (c : (j : Fin m) → Fin (r j) → ℂ) (σ : ℝ) (α β : ℚ) {φ : ℝ → ℝ} (hφ : IsTest φ)
    (hφ0 : ∀ v : ℝ, 0 ≤ φ v) (hφs : tsupport φ ⊆ Ioo (α : ℝ) β)
    (hpos : 0 < σ * dirPair r θ F c φ) :
    ∃ p : ℕ × ℚ, 0 < σ * dirPair r θ F c (famTest ψ α β p) := by
  -- room between the support of `φ` and the ends
  obtain ⟨δ, hδ, hδs⟩ :=
    (hφ.2 : IsCompact (tsupport φ)).exists_cthickening_subset_open isOpen_Ioo hφs
  -- the reflected mollifier, for the orientation of `PairingIntegralSwap`
  set ψr : ℝ → ℝ := fun w : ℝ => ψ (-w) with hψr_def
  have hψr : IsTest ψr := NewCoordOsc.isTest_reflect hψ
  have hψr1 : (∫ v : ℝ, ψr v) = 1 := by
    rw [hψr_def, integral_neg_eq_self ψ volume, hψ1]
  -- `MollifierPairing`
  have hT : Tendsto (fun ε : ℝ => σ * dirPair r θ F c
      (fun v : ℝ => ∫ s : ℝ, ε⁻¹ * ψr (s / ε) * φ (v - s))) (𝓝[>] 0)
      (𝓝 (σ * dirPair r θ F c φ)) := by
    unfold dirPair
    refine Tendsto.const_mul σ (tendsto_finsetSum _ fun (j : Fin m) _ =>
      tendsto_finsetSum _ fun (l : Fin (r j)) _ => ?_)
    exact (Complex.continuous_re.tendsto _).comp
      ((mollifierPairing _ (hF j l) ψr φ hψr hφ hψr1).const_mul (c j l))
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun (n : ℕ) => by
        show (0 : ℝ) < 1 / ((n : ℝ) + 1)
        positivity⟩
  obtain ⟨n, hn1, hn2⟩ := ((hseq.eventually (hT.eventually (lt_mem_nhds hpos))).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hδ)))).exists
  set a : ℝ := (n : ℝ) + 1 with ha_def
  have ha : 0 < a := by positivity
  set ψn : ℝ → ℝ := fun u : ℝ => a * ψ (a * u) with hψn_def
  have hψn : IsTest ψn := NewCoordOsc.isTest_dilate hψ ha.ne'
  -- the mollified test as an integral of translates
  have hmoll : (fun v : ℝ => ∫ s : ℝ, (1 / a)⁻¹ * ψr (s / (1 / a)) * φ (v - s)) =
      fun v : ℝ => ∫ t : ℝ, φ t * ψn (t - v) := by
    funext (v : ℝ)
    rw [← integral_sub_left_eq_self _ volume v]
    congr 1
    funext (t : ℝ)
    simp only [hψr_def, hψn_def, one_div, inv_inv, div_inv_eq_mul]
    rw [show -((v - t) * a) = a * (t - v) by ring, show v - (v - t) = t by ring]
    ring
  -- `PairingIntegralSwap`
  obtain ⟨C, hC⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2
  have hswap := NewCoordOsc.dirPair_integral_swap r θ F hF c hψn hφ.1.continuous.measurable
    (C := C) (fun t : ℝ => by simpa [Real.norm_eq_abs] using hC t) hφ.2
  set G : ℝ → ℝ := fun t : ℝ => σ * dirPair r θ F c (fun v : ℝ => ψn (t - v)) with hG_def
  have hGc : Continuous G :=
    continuous_const.mul (continuous_dirPair_translate r θ F hF c hψn)
  have hint : 0 < ∫ t : ℝ, φ t * G t := by
    have e : (∫ t : ℝ, φ t * G t) =
        σ * ∫ t : ℝ, φ t * dirPair r θ F c (fun v : ℝ => ψn (t - v)) := by
      rw [← integral_const_mul]
      congr 1
      funext (t : ℝ)
      simp only [hG_def]
      ring
    rw [e, ← hswap, ← hmoll]
    exact hn1
  -- a point where `G > 0`, in the support of `φ`
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, 0 < φ t₀ * G t₀ := by
    by_contra hne
    push Not at hne
    exact absurd hint (not_lt.2 (integral_nonpos fun t : ℝ => hne t))
  have hφt₀ : φ t₀ ≠ 0 := fun h0 : φ t₀ = 0 => by
    rw [h0, zero_mul] at ht₀
    exact lt_irrefl 0 ht₀
  have hGt₀ : 0 < G t₀ := pos_of_mul_pos_right ht₀ (hφ0 t₀)
  have ht₀s : t₀ ∈ tsupport φ := subset_tsupport φ hφt₀
  -- a rational point nearby
  obtain ⟨η, hη, hηG⟩ :=
    Metric.eventually_nhds_iff.1 ((hGc.tendsto t₀).eventually (lt_mem_nhds hGt₀))
  have hκ : 0 < min η (δ / 2) := lt_min hη (half_pos hδ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t₀ < t₀ + min η (δ / 2) by linarith)
  have hqη : (q : ℝ) - t₀ < η := by linarith [min_le_left η (δ / 2)]
  have hqδ : (q : ℝ) - t₀ < δ / 2 := by linarith [min_le_right η (δ / 2)]
  have ha1 : 0 < 1 / a := by positivity
  have hcond : (α : ℝ) < (q : ℝ) - 1 / a ∧ (q : ℝ) + 1 / a < β := by
    have h1 : (q : ℝ) - 1 / a ∈ Ioo (α : ℝ) β := hδs (Metric.mem_cthickening_of_dist_le _ t₀ δ _
      ht₀s (by rw [Real.dist_eq, abs_le]; constructor <;> linarith))
    have h2 : (q : ℝ) + 1 / a ∈ Ioo (α : ℝ) β := hδs (Metric.mem_cthickening_of_dist_le _ t₀ δ _
      ht₀s (by rw [Real.dist_eq, abs_le]; constructor <;> linarith))
    exact ⟨h1.1, h2.2⟩
  refine ⟨(n, q), ?_⟩
  have e : famTest ψ α β (n, q) = fun v : ℝ => ψn ((q : ℝ) - v) := by
    unfold famTest
    rw [ite_eq_left hcond]
  rw [e]
  exact hηG (show dist (q : ℝ) t₀ < η by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

end LimitSigns

open LimitSigns

/-- **Round 5a, block P.** `FixedTestsCover`: the fixed family `famTest`, enumerated by
`Denumerable.ofNat (ℕ × ℚ)`, witnesses the signs uniformly over unit directions. -/
theorem fixedTestsCover : FixedTestsCover := by
  obtain ⟨ψ, hψ, hψ0, hψ1, hψs⟩ := NewCoordOsc.exists_mollifier (one_pos : (0 : ℝ) < 1)
  refine ⟨fun (α β : ℚ) (i : ℕ) => famTest ψ α β (Denumerable.ofNat (ℕ × ℚ) i),
    fun (α β : ℚ) (i : ℕ) => ⟨isTest_famTest hψ α β _, famTest_nonneg hψ0 α β _,
      tsupport_famTest hψs α β _⟩, ?_⟩
  intro m isReal r θ F hF B α β _hαβ hyp
  have hS := sphere_compact isReal r
  have hN : ∀ h : Fin (B + 1), ∃ N : ℕ, ∀ c ∈ {c : (j : Fin m) → Fin (r j) → ℂ |
      c ∈ coeffSpace isReal r ∧ ‖c‖ = 1}, ∃ i : ℕ, i < N ∧
        0 < (-1) ^ (h : ℕ) * dirPair r θ F c (famTest ψ (α h) (β h)
          (Denumerable.ofNat (ℕ × ℚ) i)) := by
    intro (h : Fin (B + 1))
    obtain ⟨t, ht⟩ := hS.elim_finite_subcover
      (fun i : ℕ => {c : (j : Fin m) → Fin (r j) → ℂ | 0 < (-1) ^ (h : ℕ) *
        dirPair r θ F c (famTest ψ (α h) (β h) (Denumerable.ofNat (ℕ × ℚ) i))})
      (fun i : ℕ => isOpen_lt continuous_const
        (continuous_const.mul (continuous_dirPair r θ F _)))
      (fun (c : (j : Fin m) → Fin (r j) → ℂ)
          (hc : c ∈ {c : (j : Fin m) → Fin (r j) → ℂ | c ∈ coeffSpace isReal r ∧ ‖c‖ = 1}) => by
        have hc0 : c ≠ 0 := fun h0 : c = 0 => by
          have h2 := hc.2
          rw [h0, norm_zero] at h2
          exact zero_ne_one h2
        obtain ⟨φ, hφ, hφ0, hφs, hpos⟩ := hyp c hc.1 hc0 h
        obtain ⟨p, hp⟩ := fixedTestsDense hψ hψ1 r θ F hF c _ (α h) (β h) hφ hφ0 hφs hpos
        obtain ⟨i, hi⟩ : ∃ i : ℕ, Denumerable.ofNat (ℕ × ℚ) i = p := ⟨_, Denumerable.ofNat_encode p⟩
        refine mem_iUnion.2 ⟨i, ?_⟩
        show 0 < (-1) ^ (h : ℕ) * dirPair r θ F c (famTest ψ (α h) (β h)
          (Denumerable.ofNat (ℕ × ℚ) i))
        rw [hi]
        exact hp)
    obtain ⟨N, hN⟩ := t.exists_nat_subset_range
    refine ⟨N, fun (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ {c : (j : Fin m) → Fin (r j) → ℂ |
      c ∈ coeffSpace isReal r ∧ ‖c‖ = 1}) => ?_⟩
    obtain ⟨i, hi, hci⟩ := mem_iUnion₂.1 (ht hc)
    exact ⟨i, Finset.mem_range.1 (hN hi), hci⟩
  choose N hN using hN
  refine ⟨Finset.univ.sup N, fun (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r)
    (hc1 : ‖c‖ = 1) (h : Fin (B + 1)) => ?_⟩
  obtain ⟨i, hi, hpos⟩ := hN h c ⟨hc, hc1⟩
  exact ⟨i, lt_of_lt_of_le hi (Finset.le_sup (Finset.mem_univ h)), hpos⟩

end

end LocalSigns

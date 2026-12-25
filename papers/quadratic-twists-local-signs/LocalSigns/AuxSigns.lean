import LocalSigns.Stage5

set_option autoImplicit false

/-!
# Round 5a, block A: (2.7) under the auxiliary weights (§7)

`auxSignChanges : DirichletInverseExists → CoordRelation → LocalZIntegrable → FixedTestsCover →
AuxSignChanges`. The proved inputs are used directly: `proposition_6_1_holds`,
`proposition_5_3_holds`, `proposition_5_1_holds`, `limitObjectExists`, `adaptedBasis`,
`auxProbBridge`, `lemma52` with `noiseKernelBound`, and `SignsTools.signsToChanges`,
`SignsTools.openSignEvent`, `SignsTools.thresholdOrder`. The four hypotheses are the targets of
blocks R and P, supplied in `Coords.lean` and `LimitSigns.lean`.

The window
endpoints `c, d` of the statement are called `lo, hi` here, since `c` is a coefficient vector.
1. `adaptedBasis` gives `b`, `q`, `g`; `thresholdOrder` gives the threshold of
   `Proposition_6_1`; `DirichletInverseExists` gives `ρ`.
2. `B + 2` ordered rational intervals `(α h, β h)`, equally spaced in `(p, p') ⊂ (lo, hi)`.
3. Limit side: `Proposition_6_1` (sign of `φ₊` or `φ₋` chosen by the parity of `h`) and
   `FixedTestsCover` (admissibility from `lemma52`) put a.s. every `ω` in some event `E n`. The
   events increase, so `μ (E n) → μ (⋃ E n) = 1` (`tendsto_measure_iUnion_atTop`).
4. For `n` with `μ (E n) > 1 - ε/2`: `Proposition_5_3` on the coordinates `(j, l, h, i)`,
   indexed through `e : Fin N ≃ Idx` (`signFun_limit`, `signFun_arith`; M2); the open-set
   inequality (`open_le_liminf`) for the open set `O` of `openSignEvent`; `auxProbBridge`.
5. `Proposition_5_1` (first conjunct): the weight of `∃ j, B_{λ_j}(1/T) = 0` tends to `0`.
6. Deterministic step (`changes_of_good`): off both bad sets, `CoordRelation`, normalization,
   `LocalZIntegrable` and `signsToChanges` give every nonzero direction `B + 1` sign changes.
7. `bad_weight_lt` adds the two bad weights: `< ε/2 + ε/2`.

Checked by the author only (same model family; not an independent review, not adopted).
-/

namespace LocalSigns

open Complex Real MeasureTheory ProbabilityTheory Set Filter Topology Classical
open scoped ENNReal NNReal

noncomputable section

namespace AuxSigns

/-- The unit sphere of `coeffSpace` (sup norm) is compact. -/
lemma sphere_compact {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ) :
    IsCompact {c : (j : Fin m) → Fin (r j) → ℂ | c ∈ coeffSpace isReal r ∧ ‖c‖ = 1} := by
  have h1 : IsCompact (Metric.sphere (0 : (j : Fin m) → Fin (r j) → ℂ) 1) := isCompact_sphere 0 1
  have h2 : IsClosed ((coeffSpace isReal r : Submodule ℝ ((j : Fin m) → Fin (r j) → ℂ)) :
      Set ((j : Fin m) → Fin (r j) → ℂ)) := Submodule.isClosed_of_finiteDimensional _
  convert h1.inter_left h2 using 1
  ext c
  simp

/-- Normalizing a nonzero coefficient vector `c` stays in `coeffSpace`, has norm `1`, and scales
the real pairing sums by `‖c‖⁻¹`. -/
lemma normalize {m : ℕ} (isReal : Fin m → Prop) (r : Fin m → ℕ)
    (c : (j : Fin m) → Fin (r j) → ℂ) (hc : c ∈ coeffSpace isReal r) (h0 : c ≠ 0) :
    ((‖c‖⁻¹ : ℝ) • c) ∈ coeffSpace isReal r ∧ ‖(‖c‖⁻¹ : ℝ) • c‖ = 1 ∧ 0 < ‖c‖ ∧
      ∀ a : (j : Fin m) → Fin (r j) → ℂ,
        (∑ j : Fin m, ∑ l : Fin (r j), (c j l * a j l).re) =
          ‖c‖ * ∑ j : Fin m, ∑ l : Fin (r j), ((((‖c‖⁻¹ : ℝ) • c) j l) * a j l).re := by
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 h0
  refine ⟨Submodule.smul_mem _ _ hc, ?_, hpos, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  · intro a
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (l : Fin (r j)) _ => ?_
    simp only [Pi.smul_apply, Complex.real_smul]
    rw [mul_assoc, Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- The index set of the coordinates of §7: `(j, l, h, i)`, with `M` blocks and `n` tests per
block. -/
abbrev Idx {m : ℕ} (r : Fin m → ℕ) (M n : ℕ) : Type :=
  Σ j : Fin m, Fin (r j) × Fin M × Fin n

/-- The sign functional on (direction, array): `(-1)^h ∑_{j,l} Re(c_{jl} a_{(j,l,h,i)})`. -/
def signFun {m : ℕ} (r : Fin m → ℕ) (M n N : ℕ) (e : Fin N ≃ Idx r M n)
    (h : Fin M) (i : Fin n) (c : (j : Fin m) → Fin (r j) → ℂ) (a : Fin N → ℂ) : ℝ :=
  (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (r j), (c j l * a (e.symm ⟨j, (l, h, i)⟩)).re

lemma signFun_continuous {m : ℕ} (r : Fin m → ℕ) (M n N : ℕ) (e : Fin N ≃ Idx r M n)
    (h : Fin M) (i : Fin n) :
    Continuous fun p : ((j : Fin m) → Fin (r j) → ℂ) × (Fin N → ℂ) =>
      signFun r M n N e h i p.1 p.2 := by
  unfold signFun
  fun_prop

/-- The sign functional of the limit vector is `(-1)^h dirPair` (the
coordinate is written as a function of the whole index to avoid a dependent rewrite). -/
lemma signFun_limit {m : ℕ} (A : ArithData m) (W : KernelData m) {Ω : Type}
    (G : Fin m → ℂ → Ω → ℂ) (q : (j : Fin m) → Fin (W.r j) → ℤ) (M n N : ℕ)
    (ψ : Fin M → Fin n → ℝ → ℝ) (e : Fin N ≃ Idx W.r M n) (x : Ω) (h : Fin M)
    (i : Fin n) (c : (j : Fin m) → Fin (W.r j) → ℂ) :
    signFun W.r M n N e h i c (fun k : Fin N =>
      lapPair (fun z : ℂ => z ^ ((((q (e k).1 (e k).2.1 : ℝ) - A.κ (e k).1 / 2) : ℝ) : ℂ) *
        Complex.exp (G (e k).1 z x)) 1 (ψ (e k).2.2.1 (e k).2.2.2)) =
      (-1) ^ (h : ℕ) * dirPair W.r (dirExp q A.κ) (fun (j : Fin m) (z : ℂ) =>
        Complex.exp (G j z x)) c (ψ h i) := by
  let Φ : Idx W.r M n → ℂ := fun p : Idx W.r M n =>
    lapPair (fun z : ℂ => z ^ ((((q p.1 p.2.1 : ℝ) - A.κ p.1 / 2) : ℝ) : ℂ) *
      Complex.exp (G p.1 z x)) 1 (ψ p.2.2.1 p.2.2.2)
  have hΦ : ∀ p : Idx W.r M n, Φ (e (e.symm p)) = Φ p := fun p : Idx W.r M n => by
    rw [Equiv.apply_symm_apply]
  have hterm : ∀ (j : Fin m) (l : Fin (W.r j)),
      (c j l * Φ (e (e.symm ⟨j, (l, h, i)⟩))).re = (c j l * Φ ⟨j, (l, h, i)⟩).re :=
    fun (j : Fin m) (l : Fin (W.r j)) => by rw [hΦ]
  calc _ = (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j),
          (c j l * Φ (e (e.symm ⟨j, (l, h, i)⟩))).re := rfl
    _ = (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j), (c j l * Φ ⟨j, (l, h, i)⟩).re := by
          simp only [hterm]
    _ = _ := rfl

/-- The sign functional of the arithmetic vector of pairings `(∫ Z_{j,l,D} φ_{h,i})`. -/
lemma signFun_arith {m : ℕ} (A : ArithData m) (W : KernelData m)
    (b : (j : Fin m) → Fin (W.r j) → Fin (W.r j) → ℝ) (q : (j : Fin m) → Fin (W.r j) → ℤ)
    (ρ : Fin m → ℕ → ℂ) (Y : ℕ) (T : ℝ) (D : ℤ) (M n N : ℕ)
    (ψ : Fin M → Fin n → ℝ → ℝ) (e : Fin N ≃ Idx W.r M n) (h : Fin M)
    (i : Fin n) (c : (j : Fin m) → Fin (W.r j) → ℂ) :
    signFun W.r M n N e h i c (fun k : Fin N => ∫ v : ℝ,
      localZ A W (e k).1 (b (e k).1 (e k).2.1) (q (e k).1 (e k).2.1) (ρ (e k).1) Y T D v *
        (ψ (e k).2.2.1 (e k).2.2.2 v : ℂ)) =
      (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j),
        (c j l * ∫ v : ℝ, localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h i v : ℂ)).re := by
  let Φ : Idx W.r M n → ℂ := fun p : Idx W.r M n => ∫ v : ℝ,
    localZ A W p.1 (b p.1 p.2.1) (q p.1 p.2.1) (ρ p.1) Y T D v * (ψ p.2.2.1 p.2.2.2 v : ℂ)
  have hΦ : ∀ p : Idx W.r M n, Φ (e (e.symm p)) = Φ p := fun p : Idx W.r M n => by
    rw [Equiv.apply_symm_apply]
  have hterm : ∀ (j : Fin m) (l : Fin (W.r j)),
      (c j l * Φ (e (e.symm ⟨j, (l, h, i)⟩))).re = (c j l * Φ ⟨j, (l, h, i)⟩).re :=
    fun (j : Fin m) (l : Fin (W.r j)) => by rw [hΦ]
  calc _ = (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j),
          (c j l * Φ (e (e.symm ⟨j, (l, h, i)⟩))).re := rfl
    _ = (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j), (c j l * Φ ⟨j, (l, h, i)⟩).re := by
          simp only [hterm]
    _ = _ := rfl

/-- The open-set inequality for the convergence in distribution of `Proposition_5_3`. -/
lemma open_le_liminf {N : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (w : ℝ → ℤ → ℝ) (U : ℝ → ℤ → (Fin N → ℂ)) (Z : Ω → (Fin N → ℂ))
    (h : TendstoInDistribution U atTop Z (fun X : ℝ => auxProb (w X) X) μ)
    (S : Set (Fin N → ℂ)) (hS : IsOpen S) :
    μ (Z ⁻¹' S) ≤ atTop.liminf (fun X : ℝ => auxProb (w X) X (U X ⁻¹' S)) := by
  have key := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.tendsto hS
  simp only [ProbabilityMeasure.coe_mk] at key
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hS.measurableSet] at key
  convert key using 2
  funext X
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable X) hS.measurableSet]

/-- The weight of a bad set is less than `ε` when the bad set lies in the union of the
complement of a set of weight `> 1 - ε/2` and a set of weight `< ε/2`. -/
lemma bad_weight_lt (s : Finset ℤ) (w : ℤ → ℝ) (hw : ∀ D : ℤ, 0 ≤ w D) (P Q R : ℤ → Prop)
    {iP : DecidablePred P} {iQ : DecidablePred Q} {iR : DecidablePred R}
    (hPQR : ∀ D ∈ s, P D → ¬ Q D ∨ R D) (ε : ℝ) (hs : ∑ D ∈ s, w D = 1)
    (hQ : 1 - ε / 2 < ∑ D ∈ s.filter Q, w D) (hR : ∑ D ∈ s.filter R, w D < ε / 2) :
    ∑ D ∈ s.filter P, w D < ε := by
  rw [Finset.sum_filter] at hQ hR ⊢
  have hle : ∑ D ∈ s, (if P D then w D else 0) ≤
      ∑ D ∈ s, ((w D - if Q D then w D else 0) + if R D then w D else 0) := by
    refine Finset.sum_le_sum fun (D : ℤ) (hD : D ∈ s) => ?_
    have h1 := hPQR D hD
    have h2 := hw D
    split_ifs with hp hq hr hr <;> simp_all
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs] at hle
  linarith

/-- If every nonzero direction has at least `B + 1` sign changes, the infimum is not `≤ B`. -/
lemma not_iInf_le {m : ℕ} (A : ArithData m) (W : KernelData m) (B : ℕ)
    (Fu : ((j : Fin m) → Fin (W.r j) → ℂ) → ℕ∞)
    (h : ∀ u ∈ directions A W, u ≠ 0 → ((B + 1 : ℕ) : ℕ∞) ≤ Fu u) :
    ¬ (⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ) (_ : u ∈ directions A W ∧ u ≠ 0), Fu u) ≤ B := by
  intro hle
  have h1 : ((B + 1 : ℕ) : ℕ∞) ≤ ⨅ (u : (j : Fin m) → Fin (W.r j) → ℂ)
      (_ : u ∈ directions A W ∧ u ≠ 0), Fu u :=
    le_iInf₂ fun (u : (j : Fin m) → Fin (W.r j) → ℂ) (hu : u ∈ directions A W ∧ u ≠ 0) =>
      h u hu.1 hu.2
  have h2 := h1.trans hle
  norm_cast at h2
  omega

/-- **The deterministic step of §7.** Fix `Y`, `T > 0` and `D` with every `B_{λ_j}(1/T) ≠ 0`,
`B + 1` ordered sets `K h` in `(lo, hi)`, and nonnegative tests `ψ h i` supported in `K h`.
Suppose every unit direction `c` of `coeffSpace` has, for each `h`, some `i` with
`(-1)^h ∑_{j,l} Re(c_{jl} ∫ Z_{j,l,D} ψ_{h,i}) > 0`. Then every nonzero direction `u` has at
least `B` sign changes on `I_T = windowI lo hi T`. -/
theorem changes_of_good (hC : CoordRelation) (hI : LocalZIntegrable)
    {m : ℕ} (A : ArithData m) (W : KernelData m) (hA : A.Hyp) (hW : W.AnalyticHyp)
    (b : (j : Fin m) → Fin (W.r j) → Fin (W.r j) → ℝ) (q : (j : Fin m) → Fin (W.r j) → ℤ)
    (ρ : Fin m → ℕ → ℂ) (hb : ∀ j : Fin m, LinearIndependent ℝ (b j))
    (hρ : ∀ j : Fin m, A.isReal j → ∀ t : ℕ, (ρ j t).im = 0)
    (Y : ℕ) (T : ℝ) (D : ℤ) (hT : 0 < T)
    (hB0 : ∀ j : Fin m, dirPoly Y (ρ j) D ((1 / T : ℝ) : ℂ) ≠ 0)
    (lo hi : ℝ) (hlohi : lo < hi) (B n : ℕ) (K : Fin (B + 1) → Set ℝ)
    (ψ : Fin (B + 1) → Fin n → ℝ → ℝ)
    (hK : ∀ h : Fin (B + 1), K h ⊆ Ioo lo hi)
    (hord : ∀ h k : Fin (B + 1), h < k → ∀ x ∈ K h, ∀ y ∈ K k, x < y)
    (hψ : ∀ (h : Fin (B + 1)) (i : Fin n), IsTest (ψ h i))
    (hψ0 : ∀ (h : Fin (B + 1)) (i : Fin n) (x : ℝ), 0 ≤ ψ h i x)
    (hψK : ∀ (h : Fin (B + 1)) (i : Fin n) (x : ℝ), ψ h i x ≠ 0 → x ∈ K h)
    (hgood : ∀ c ∈ coeffSpace A.isReal W.r, ‖c‖ = 1 → ∀ h : Fin (B + 1), ∃ i : Fin n,
      0 < (-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j),
        (c j l * ∫ v : ℝ, localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h i v : ℂ)).re) :
    ∀ u ∈ directions A W, u ≠ 0 →
      (B : ℕ∞) ≤ signChanges (dirComb A W u (fun t : ℕ => kronecker D t)) (windowI lo hi T) := by
  intro u hu hu0
  obtain ⟨cc, hcc, hcc0, hrel⟩ := hC m A W hA hW b q ρ hb hρ Y T D hT hB0 u hu
  have hcc0' : cc ≠ 0 := fun hc : cc = 0 => hu0 (hcc0.1 hc)
  obtain ⟨hn1, hn2, hpos, hsum⟩ := normalize A.isReal W.r cc hcc hcc0'
  choose i hgi using hgood _ hn1 hn2
  let f : ℝ → ℝ := fun v : ℝ =>
    ∑ j : Fin m, ∑ l : Fin (W.r j), (cc j l * localZ A W j (b j l) (q j l) (ρ j) Y T D v).re
  have hint : ∀ h : Fin (B + 1), ∫ v : ℝ, f v * ψ h (i h) v =
      ∑ j : Fin m, ∑ l : Fin (W.r j),
        (cc j l * ∫ v : ℝ, localZ A W j (b j l) (q j l) (ρ j) Y T D v *
          (ψ h (i h) v : ℂ)).re := by
    intro h
    have hZ : ∀ (j : Fin m) (l : Fin (W.r j)), Integrable (fun v : ℝ =>
        localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h (i h) v : ℂ)) :=
      fun (j : Fin m) (l : Fin (W.r j)) =>
        hI m A W hA hW j (b j l) (q j l) (ρ j) Y T D hT (ψ h (i h)) (hψ h (i h))
    have hZ' : ∀ (j : Fin m) (l : Fin (W.r j)), Integrable (fun v : ℝ =>
        (cc j l * (localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h (i h) v : ℂ))).re) :=
      fun (j : Fin m) (l : Fin (W.r j)) => ((hZ j l).const_mul (cc j l)).re
    calc ∫ v : ℝ, f v * ψ h (i h) v
        = ∫ v : ℝ, ∑ j : Fin m, ∑ l : Fin (W.r j),
            (cc j l * (localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h (i h) v : ℂ))).re := by
          congr 1
          funext v
          simp only [f, Finset.sum_mul]
          refine Finset.sum_congr rfl fun (j : Fin m) _ => Finset.sum_congr rfl
            fun (l : Fin (W.r j)) _ => ?_
          rw [← mul_assoc, Complex.re_mul_ofReal]
      _ = ∑ j : Fin m, ∑ l : Fin (W.r j), ∫ v : ℝ,
            (cc j l * (localZ A W j (b j l) (q j l) (ρ j) Y T D v * (ψ h (i h) v : ℂ))).re := by
          rw [integral_finsetSum _ fun (j : Fin m) _ =>
            integrable_finsetSum _ fun (l : Fin (W.r j)) _ => hZ' j l]
          refine Finset.sum_congr rfl fun (j : Fin m) _ => ?_
          rw [integral_finsetSum _ fun (l : Fin (W.r j)) _ => hZ' j l]
      _ = _ := by
          refine Finset.sum_congr rfl fun (j : Fin m) _ => Finset.sum_congr rfl
            fun (l : Fin (W.r j)) _ => ?_
          have h1 := integral_re ((hZ j l).const_mul (cc j l))
          simp only [RCLike.re_to_complex] at h1
          rw [h1, integral_const_mul]
  refine SignsTools.signsToChanges f (dirComb A W u (fun t : ℕ => kronecker D t)) T lo hi B hT
    hlohi ?_ K (fun h : Fin (B + 1) => ψ h (i h)) hK hord
    (fun (h : Fin (B + 1)) (x : ℝ) => hψ0 h (i h) x)
    (fun (h : Fin (B + 1)) (x : ℝ) => hψK h (i h) x) ?_
  · intro x hx
    have hx0 : 0 < x := (Real.exp_pos _).trans hx.1
    have h1 := hrel (-(Real.log x) / T)
    have h2 : -((-(Real.log x) / T) * T) = Real.log x := by
      field_simp
    rw [h2, Real.exp_log hx0] at h1
    exact h1
  · intro h
    rw [hint h, hsum]
    have h1 := hgi h
    calc (0 : ℝ) < ‖cc‖ * ((-1) ^ (h : ℕ) * ∑ j : Fin m, ∑ l : Fin (W.r j),
          ((‖cc‖⁻¹ • cc) j l * ∫ v : ℝ, localZ A W j (b j l) (q j l) (ρ j) Y T D v *
            (ψ h (i h) v : ℂ)).re) := mul_pos hpos h1
      _ = _ := by ring

end AuxSigns

/-- **(2.7) under the auxiliary weights** (§7, before the transfer to the original samples),
assuming blocks R (`DirichletInverseExists`, `CoordRelation`, `LocalZIntegrable`) and P
(`FixedTestsCover`) of `Interfaces5a.lean`. -/
theorem auxSignChanges (hD : DirichletInverseExists) (hC : CoordRelation)
    (hI : LocalZIntegrable) (hF : FixedTestsCover) : AuxSignChanges := by
  intro m A W hA hW C₀ T w hT hw lo hi hlo hlohi B
  /- 1. Coordinates: the adapted basis, its orders, the threshold, the Dirichlet inverses. -/
  choose b q hb hq hg using fun j : Fin m => adaptedBasis m W hW.toAnalyticHyp j
  choose g hg using hg
  choose ρ hρinv hρreal using hD m A hA
  have hthr : ∀ j : Fin m, -(1 / 2 : ℝ) ≤ (q j ⟨0, hW.pos j⟩ : ℝ) - A.κ j / 2 :=
    fun j : Fin m => SignsTools.thresholdOrder m A W hW j (b j ⟨0, hW.pos j⟩)
      (q j ⟨0, hW.pos j⟩) ((hb j).ne_zero _) ⟨g j ⟨0, hW.pos j⟩, hg j ⟨0, hW.pos j⟩⟩
  /- 2. `B + 2` ordered rational intervals `(α h, β h)` in `(lo, hi)`. -/
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlohi
  obtain ⟨p', hp'1, hp'2⟩ := exists_rat_btwn hp2
  have hpp' : p < p' := by exact_mod_cast hp'1
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℚ, 0 < δ ∧ δ * ((B : ℚ) + 2) = p' - p :=
    ⟨(p' - p) / ((B : ℚ) + 2), div_pos (by linarith) (by positivity), by field_simp⟩
  let α : Fin (B + 1 + 1) → ℚ := fun h : Fin (B + 1 + 1) => p + δ * ((h : ℕ) : ℚ)
  let β : Fin (B + 1 + 1) → ℚ := fun h : Fin (B + 1 + 1) => p + δ * (((h : ℕ) : ℚ) + 1)
  have hαβ : ∀ h : Fin (B + 1 + 1), α h < β h := fun h : Fin (B + 1 + 1) => by
    simp only [α, β]
    nlinarith
  have hpα : ∀ h : Fin (B + 1 + 1), p ≤ α h := fun h : Fin (B + 1 + 1) => by
    simp only [α]
    have h0 : (0 : ℚ) ≤ ((h : ℕ) : ℚ) := by positivity
    nlinarith
  have hβp' : ∀ h : Fin (B + 1 + 1), β h ≤ p' := fun h : Fin (B + 1 + 1) => by
    simp only [β]
    have h1 : ((h : ℕ) : ℚ) + 1 ≤ (B : ℚ) + 2 := by
      have h2 : (h : ℕ) + 1 ≤ B + 2 := by omega
      exact_mod_cast h2
    nlinarith
  have hβα : ∀ h k : Fin (B + 1 + 1), h < k → β h ≤ α k :=
    fun (h k : Fin (B + 1 + 1)) (hhk : h < k) => by
      simp only [α, β]
      have h1 : ((h : ℕ) : ℚ) + 1 ≤ ((k : ℕ) : ℚ) := by
        have h2 : (h : ℕ) + 1 ≤ (k : ℕ) := hhk
        exact_mod_cast h2
      nlinarith
  have hαβR : ∀ h : Fin (B + 1 + 1), ((α h : ℚ) : ℝ) < ((β h : ℚ) : ℝ) :=
    fun h : Fin (B + 1 + 1) => by exact_mod_cast hαβ h
  have hloα : ∀ h : Fin (B + 1 + 1), lo < ((α h : ℚ) : ℝ) := fun h : Fin (B + 1 + 1) =>
    hp1.trans_le (by exact_mod_cast hpα h)
  have hβhi : ∀ h : Fin (B + 1 + 1), ((β h : ℚ) : ℝ) < hi := fun h : Fin (B + 1 + 1) =>
    (show ((β h : ℚ) : ℝ) ≤ (p' : ℝ) by exact_mod_cast hβp' h).trans_lt hp'2
  have hα0 : ∀ h : Fin (B + 1 + 1), 0 < ((α h : ℚ) : ℝ) := fun h : Fin (B + 1 + 1) =>
    hlo.trans (hloα h)
  have hK : ∀ h : Fin (B + 1 + 1), Ioo ((α h : ℚ) : ℝ) ((β h : ℚ) : ℝ) ⊆ Ioo lo hi :=
    fun (h : Fin (B + 1 + 1)) (x : ℝ) (hx : x ∈ Ioo ((α h : ℚ) : ℝ) ((β h : ℚ) : ℝ)) =>
      ⟨(hloα h).trans hx.1, hx.2.trans (hβhi h)⟩
  have hord : ∀ h k : Fin (B + 1 + 1), h < k →
      ∀ x ∈ Ioo ((α h : ℚ) : ℝ) ((β h : ℚ) : ℝ), ∀ y ∈ Ioo ((α k : ℚ) : ℝ) ((β k : ℚ) : ℝ),
        x < y :=
    fun (h k : Fin (B + 1 + 1)) (hhk : h < k) (x : ℝ)
      (hx : x ∈ Ioo ((α h : ℚ) : ℝ) ((β h : ℚ) : ℝ)) (y : ℝ)
      (hy : y ∈ Ioo ((α k : ℚ) : ℝ) ((β k : ℚ) : ℝ)) =>
      hx.2.trans_le ((show ((β h : ℚ) : ℝ) ≤ ((α k : ℚ) : ℝ) by
        exact_mod_cast hβα h k hhk).trans hy.1.le)
  /- 3. The limit side: a.s. some finite set of the fixed tests gives all the signs. -/
  obtain ⟨φs, hφs, hcover⟩ := hF
  obtain ⟨Ω, mΩ, μ, hμ, Wn, G, hWn, hG1, hG2, hG3⟩ := limitObjectExists m A.isReal
  have h61 := proposition_6_1_holds Ω μ m Wn hWn A.isReal W.r q A.κ hW.pos hq hthr G hG1 hG2 hG3
  have hadm : ∀ᵐ x ∂μ, ∀ (j : Fin m) (l : Fin (W.r j)),
      LaplaceAdmissible (fun z : ℂ => z ^ (dirExp q A.κ j l : ℂ) *
        (fun (j' : Fin m) (z' : ℂ) => Complex.exp (G j' z' x)) j z) := by
    rw [ae_all_iff]
    intro j
    rw [ae_all_iff]
    intro l
    exact (lemma52 Ω μ hμ m Wn hWn A.isReal j noiseKernel noiseKernelBound.1
      noiseKernelBound.2 (G j) (hG1 j) (hG2 j) (hG3 j) (dirExp q A.κ j l)).2
  let E : ℕ → Set Ω := fun n : ℕ => {x : Ω | ∀ c ∈ coeffSpace A.isReal W.r, ‖c‖ = 1 →
    ∀ h : Fin (B + 1 + 1), ∃ i : ℕ, i < n ∧ 0 < (-1) ^ (h : ℕ) * dirPair W.r (dirExp q A.κ)
      (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) c (φs (α h) (β h) i)}
  have hEmono : Monotone E := by
    intro n n' hnn' x hx c hc hc1 h
    obtain ⟨i, hi', hpos⟩ := hx c hc hc1 h
    exact ⟨i, lt_of_lt_of_le hi' hnn', hpos⟩
  have hEae : ∀ᵐ x ∂μ, ∃ n : ℕ, x ∈ E n := by
    filter_upwards [h61, hadm] with x hx hxa
    refine hcover m A.isReal W.r (dirExp q A.κ)
      (fun (j : Fin m) (z : ℂ) => Complex.exp (G j z x)) hxa (B + 1) α β hαβ ?_
    intro c hc hc0 h
    obtain ⟨φp, φm, hp, hm, hp0, hm0, hps, hms, hpp, hmm⟩ :=
      hx (α h) (β h) (hα0 h) (hαβR h) c hc hc0
    rcases Nat.even_or_odd (h : ℕ) with he | ho
    · exact ⟨φp, hp, hp0, hps, by rw [he.neg_one_pow, one_mul]; exact hpp⟩
    · exact ⟨φm, hm, hm0, hms, by rw [ho.neg_one_pow]; linarith⟩
  have hE1 : 1 ≤ μ (⋃ n : ℕ, E n) := by
    have h0 : μ (⋃ n : ℕ, E n)ᶜ = 0 :=
      ae_iff.1 (hEae.mono fun (x : Ω) (hx : ∃ n : ℕ, x ∈ E n) => mem_iUnion.2 hx)
    have h1 := measure_univ_le_add_compl (μ := μ) (⋃ n : ℕ, E n)
    rw [measure_univ, h0, add_zero] at h1
    exact h1
  have hElim := tendsto_measure_iUnion_atTop (μ := μ) hEmono
  /- 4. The weight of the bad set tends to zero. -/
  refine tendsto_order.2 ⟨fun (a : ℝ) (ha : a < 0) => ?_, fun (ε : ℝ) (hε : 0 < ε) => ?_⟩
  · filter_upwards [hw] with X hX
    exact ha.trans_le (Finset.sum_nonneg fun (D : ℤ) _ => hX.1 D)
  have hlt1 : ENNReal.ofReal (1 - ε / 2) < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hElim).1 _ (hlt1.trans_le hE1)).exists
  -- the coordinates `(j, l, h, i)` of Proposition 5.3, `i < n`
  let N : ℕ := Fintype.card (AuxSigns.Idx W.r (B + 1 + 1) n)
  let e : Fin N ≃ AuxSigns.Idx W.r (B + 1 + 1) n := (Fintype.equivFin _).symm
  let ψ : Fin (B + 1 + 1) → Fin n → ℝ → ℝ :=
    fun (h : Fin (B + 1 + 1)) (i : Fin n) => φs (α h) (β h) i
  have key := proposition_5_3_holds m A W hA hW.toAnalyticHyp ρ hρinv C₀ T w hT hw Ω μ Wn hWn
    G hG1 hG2 hG3 N (fun k : Fin N => (e k).1) (fun k : Fin N => b (e k).1 (e k).2.1)
    (fun k : Fin N => q (e k).1 (e k).2.1) (fun k : Fin N => g (e k).1 (e k).2.1)
    (fun k : Fin N => ψ (e k).2.2.1 (e k).2.2.2)
    (fun k : Fin N => hg (e k).1 (e k).2.1)
    (fun k : Fin N => (hφs (α (e k).2.2.1) (β (e k).2.2.1) (e k).2.2.2).1)
  let U : ℝ → ℤ → Fin N → ℂ := fun (X : ℝ) (D : ℤ) (k : Fin N) => ∫ v : ℝ,
    localZ A W (e k).1 (b (e k).1 (e k).2.1) (q (e k).1 (e k).2.1) (ρ (e k).1) (cutoffY X)
      (T X) D v * (ψ (e k).2.2.1 (e k).2.2.2 v : ℂ)
  let V : Ω → Fin N → ℂ := fun (x : Ω) (k : Fin N) =>
    lapPair (fun z : ℂ => z ^ ((((q (e k).1 (e k).2.1 : ℝ) - A.κ (e k).1 / 2) : ℝ) : ℂ) *
      Complex.exp (G (e k).1 z x)) 1 (ψ (e k).2.2.1 (e k).2.2.2)
  have hkey : TendstoInDistribution U atTop V (fun X : ℝ => auxProb (w X) X) μ := key
  -- the open sign event `O` of the array of pairings
  let O : Set (Fin N → ℂ) := {a : Fin N → ℂ |
    ∀ c ∈ {c : (j : Fin m) → Fin (W.r j) → ℂ | c ∈ coeffSpace A.isReal W.r ∧ ‖c‖ = 1},
      ∀ h : Fin (B + 1 + 1), ∃ i : Fin n, 0 < AuxSigns.signFun W.r (B + 1 + 1) n N e h i c a}
  have hO : IsOpen O :=
    SignsTools.openSignEvent ((j : Fin m) → Fin (W.r j) → ℂ) (Fin N → ℂ) (Fin (B + 1 + 1))
      (Fin n) (AuxSigns.signFun W.r (B + 1 + 1) n N e)
      (fun (h : Fin (B + 1 + 1)) (i : Fin n) =>
        AuxSigns.signFun_continuous W.r (B + 1 + 1) n N e h i) _
      (AuxSigns.sphere_compact A.isReal W.r)
  have hEO : E n ⊆ V ⁻¹' O := by
    intro x hx c hc h
    obtain ⟨i, hi', hpos⟩ := hx c hc.1 hc.2 h
    refine ⟨⟨i, hi'⟩, ?_⟩
    rw [AuxSigns.signFun_limit A W G q (B + 1 + 1) n N ψ e x h ⟨i, hi'⟩ c]
    exact hpos
  have hlim : ENNReal.ofReal (1 - ε / 2) <
      atTop.liminf (fun X : ℝ => auxProb (w X) X (U X ⁻¹' O)) :=
    hn.trans_le ((measure_mono hEO).trans (AuxSigns.open_le_liminf μ w U V hkey O hO))
  have hev := Filter.eventually_lt_of_lt_liminf hlim
  have h51 := (proposition_5_1_holds m A hA ρ hρinv C₀ T w hT hw).1
  have h51ev := (tendsto_order.1 h51).2 (ε / 2) (by positivity)
  have hTpos : ∀ᶠ X in atTop, 0 < T X := hT.1.eventually_gt_atTop 0
  filter_upwards [hev, h51ev, hTpos, hw] with X hX1 hX2 hX3 hX4
  have hX1' : ENNReal.ofReal (1 - ε / 2) < auxProb (w X) X (U X ⁻¹' O) := hX1
  rw [(auxProbBridge X (w X) hX4.1 hX4.2.2.1).1 (U X ⁻¹' O),
    ENNReal.ofReal_lt_ofReal_iff'] at hX1'
  refine AuxSigns.bad_weight_lt (auxRange X) (w X) hX4.1 _ _ _ ?_ ε hX4.2.2.1 hX1'.1 hX2
  /- 5. On the good event every nonzero direction has `B + 1` sign changes. -/
  intro D _ hbad
  by_contra hcon
  obtain ⟨hDO, hDB⟩ := not_or.1 hcon
  have hDO' : U X D ∈ O := not_not.1 hDO
  have hDB' : ∀ j : Fin m, dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) ≠ 0 :=
    fun (j : Fin m) (hj : dirPoly (cutoffY X) (ρ j) D ((1 / T X : ℝ) : ℂ) = 0) => hDB ⟨j, hj⟩
  refine AuxSigns.not_iInf_le A W B
    (fun u : (j : Fin m) → Fin (W.r j) → ℂ =>
      signChanges (dirComb A W u (fun t : ℕ => kronecker D t)) (windowI lo hi (T X))) ?_ hbad
  intro u hu hu0
  refine AuxSigns.changes_of_good hC hI A W hA hW.toAnalyticHyp b q ρ hb hρreal (cutoffY X)
    (T X) D hX3 hDB' lo hi hlohi (B + 1) n
    (fun h : Fin (B + 1 + 1) => Ioo ((α h : ℚ) : ℝ) ((β h : ℚ) : ℝ)) ψ hK hord
    (fun (h : Fin (B + 1 + 1)) (i : Fin n) => (hφs (α h) (β h) i).1)
    (fun (h : Fin (B + 1 + 1)) (i : Fin n) => (hφs (α h) (β h) i).2.1) ?_ ?_ u hu hu0
  · intro h i x hx
    exact (hφs (α h) (β h) i).2.2 (subset_tsupport (φs (α h) (β h) i) hx)
  · intro c hc hc1 h
    obtain ⟨i, hi'⟩ := hDO' c ⟨hc, hc1⟩ h
    refine ⟨i, ?_⟩
    rw [← AuxSigns.signFun_arith A W b q ρ (cutoffY X) (T X) D (B + 1 + 1) n N ψ e h i c]
    exact hi'

end

end LocalSigns

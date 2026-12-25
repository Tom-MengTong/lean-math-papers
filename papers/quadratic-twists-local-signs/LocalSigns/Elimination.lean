import Mathlib

set_option linter.unusedSectionVars false

/-!
# The dimension argument of Proposition 6.1, in abstract form

The paper, §6.4 (*Eliminating the remaining directions*). In the manuscript, `E₀` is the
whole real coefficient space, and `E_h` consists of the tuples of `E_{h-1}` satisfying

  `|⟨Y_P, φ⟩| ≤ M ‖φ‖_∞` for all real tests `φ` supported in `J_h`, with one finite `M`  (6.5).

A direction is chosen measurably from `E_{h-1}` using the noise up to `l_h`, and Lemma 6.3 says
that such a direction fails (6.5) on the next interval almost surely. Hence the dimension drops
at every step where `E_{h-1} ≠ 0`, and `E_{D*} = 0` almost surely.

This file proves that argument with the analytic input (Lemma 6.3) as a hypothesis:

* `LocalSigns.survive`: the subspace defined by countably many linear constraints
  `|g_k(v)| ≤ M c_k` with a common finite `M`, the abstract form of (6.5) on a countable
  family of tests;
* `LocalSigns.exists_measurable_selection`: a measurable choice of a nonzero vector, lying in the
  random subspace whenever that subspace is nonzero. The proof is the manuscript's construction
  with nested closed balls of radii `2^{-n}` around a dense sequence;
* `LocalSigns.ae_iInf_survive_eq_bot`: the elimination. If every direction that is measurable
  for `𝓕 h` almost surely fails the constraints of step `h`, and the constraints of step `h` are
  measurable for `𝓕 (h+1)`, then after `dim V` steps no nonzero vector survives, almost surely.

The constraints `g` play the role of the pairings `P ↦ ⟨Y_P, φ_{h,i}⟩` with a countable dense
family of tests `φ_{h,i}` on `J_h`, and `c` the role of `‖φ_{h,i}‖_∞`. Connecting these to the
random distributions of §5–§6 is not done here.
-/

namespace LocalSigns

open MeasureTheory Filter Topology Set Metric

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The vectors `v` with `|g k v| ≤ M * c k` for all `k`, for one finite `M`. -/
def survive (g : ι → V →L[ℝ] ℝ) (c : ι → ℝ) : Submodule ℝ V where
  carrier := {v | ∃ M : ℝ, ∀ k, |g k v| ≤ M * c k}
  add_mem' := by
    rintro v w ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    refine ⟨M₁ + M₂, fun k => ?_⟩
    calc |g k (v + w)| = |g k v + g k w| := by rw [map_add]
      _ ≤ |g k v| + |g k w| := abs_add_le _ _
      _ ≤ M₁ * c k + M₂ * c k := add_le_add (h₁ k) (h₂ k)
      _ = (M₁ + M₂) * c k := by ring
  zero_mem' := ⟨0, fun k => by simp⟩
  smul_mem' := by
    rintro t v ⟨M, hM⟩
    refine ⟨|t| * M, fun k => ?_⟩
    calc |g k (t • v)| = |t| * |g k v| := by rw [map_smul, smul_eq_mul, abs_mul]
      _ ≤ |t| * (M * c k) := mul_le_mul_of_nonneg_left (hM k) (abs_nonneg t)
      _ = |t| * M * c k := by ring

lemma mem_survive {g : ι → V →L[ℝ] ℝ} {c : ι → ℝ} {v : V} :
    v ∈ survive g c ↔ ∃ M : ℝ, ∀ k, |g k v| ≤ M * c k := Iff.rfl

/-! ### Measurable selection by nested balls -/

section Selection

open Classical

variable {Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V]

/-- A random set `K` hits closed sets measurably. -/
def HitsMeasurably (K : Ω → Set V) : Prop :=
  ∀ Q : Set V, IsClosed Q → MeasurableSet {ω | (K ω ∩ Q).Nonempty}

/-- The intersection of the closed balls of radius `2^{-i}` around the `L[i]`-th point of a fixed
dense sequence. -/
noncomputable def ballSet (L : List ℕ) : Set V :=
  ⋂ i ∈ Finset.range L.length,
    closedBall (TopologicalSpace.denseSeq V (L.getD i 0)) ((1 / 2 : ℝ) ^ i)

lemma isClosed_ballSet (L : List ℕ) : IsClosed (ballSet (V := V) L) :=
  isClosed_biInter fun _ _ => isClosed_closedBall

@[simp] lemma ballSet_nil : ballSet (V := V) [] = univ := by simp [ballSet]

lemma ballSet_append (L : List ℕ) (j : ℕ) :
    ballSet (V := V) (L ++ [j]) =
      ballSet L ∩ closedBall (TopologicalSpace.denseSeq V j) ((1 / 2 : ℝ) ^ L.length) := by
  ext v
  simp only [ballSet, List.length_append, List.length_singleton, Finset.mem_range, mem_iInter,
    mem_inter_iff]
  constructor
  · intro H
    refine ⟨fun i hi => ?_, ?_⟩
    · have := H i (by omega)
      rwa [List.getD_append _ _ _ _ hi] at this
    · have := H L.length (by omega)
      rwa [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self] at this
  · rintro ⟨H1, H2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ hi]
      exact H1 i hi
    · rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      simpa using H2

/-- `j` is admissible after `L`: `K ω` meets the refined ball set. -/
def Good (K : Ω → Set V) (ω : Ω) (L : List ℕ) (j : ℕ) : Prop :=
  (K ω ∩ ballSet (L ++ [j])).Nonempty

/-- The first admissible index after `L` (zero if there is none). -/
noncomputable def nextIdx (K : Ω → Set V) (ω : Ω) (L : List ℕ) : ℕ :=
  if h : ∃ j, Good K ω L j then Nat.find h else 0

/-- The indices chosen in the first `n` steps. -/
noncomputable def idxList (K : Ω → Set V) (ω : Ω) : ℕ → List ℕ
  | 0 => []
  | n + 1 => idxList K ω n ++ [nextIdx K ω (idxList K ω n)]

/-- The center of the ball chosen at step `n`. -/
noncomputable def center (K : Ω → Set V) (ω : Ω) (n : ℕ) : V :=
  TopologicalSpace.denseSeq V (nextIdx K ω (idxList K ω n))

variable {K : Ω → Set V}

lemma length_idxList (ω : Ω) (n : ℕ) : (idxList K ω n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [idxList, ih]

lemma getD_idxList (ω : Ω) {n p : ℕ} (hnp : n < p) :
    (idxList K ω p).getD n 0 = nextIdx K ω (idxList K ω n) := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hnp with hnp | rfl
    · rw [idxList, List.getD_append _ _ _ _ (by rw [length_idxList]; exact hnp), ih hnp]
    · rw [idxList, List.getD_append_right _ _ _ _ (by rw [length_idxList]), length_idxList,
        Nat.sub_self]
      simp

lemma ballSet_idxList_subset (ω : Ω) {n p : ℕ} (hnp : n < p) :
    ballSet (idxList K ω p) ⊆ closedBall (center K ω n) ((1 / 2 : ℝ) ^ n) := by
  intro v hv
  simp only [ballSet, mem_iInter, Finset.mem_range, length_idxList] at hv
  have := hv n hnp
  rwa [getD_idxList ω hnp] at this

lemma nonempty_inter_ballSet_idxList (ω : Ω) (hK : (K ω).Nonempty) (n : ℕ) :
    (K ω ∩ ballSet (idxList K ω n)).Nonempty := by
  induction n with
  | zero => simpa [idxList] using hK
  | succ n ih =>
    obtain ⟨v, hvK, hvB⟩ := ih
    have hex : ∃ j, Good K ω (idxList K ω n) j := by
      obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq V).exists_dist_lt v
        (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (idxList K ω n).length)
      refine ⟨j, v, hvK, ?_⟩
      rw [ballSet_append]
      exact ⟨hvB, by rw [mem_closedBall]; exact hj.le⟩
    have hgood : Good K ω (idxList K ω n) (nextIdx K ω (idxList K ω n)) := by
      rw [nextIdx, dite_eq_left hex]
      exact Nat.find_spec hex
    simpa [idxList, Good] using hgood

lemma measurableSet_good (hK : HitsMeasurably K) (L : List ℕ) (j : ℕ) :
    MeasurableSet {ω | Good K ω L j} :=
  hK _ (isClosed_ballSet _)

lemma measurable_nextIdx (hK : HitsMeasurably K) (L : List ℕ) :
    Measurable fun ω => nextIdx K ω L := by
  refine measurable_to_countable' fun j => ?_
  have e : (fun ω => nextIdx K ω L) ⁻¹' {j} =
      ({ω | ∃ j', Good K ω L j'} ∩ ({ω | Good K ω L j} ∩ ⋂ i ∈ Finset.range j, {ω | ¬ Good K ω L i}))
        ∪ ({ω | ¬ ∃ j', Good K ω L j'} ∩ {_ω | 0 = j}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, nextIdx, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, Finset.mem_range]
    by_cases hex : ∃ j', Good K ω L j'
    · rw [dite_eq_left hex, Nat.find_eq_iff]
      simp [hex]
    · rw [dite_eq_right hex]
      simp [hex]
  rw [e]
  have hall : MeasurableSet {ω | ∃ j', Good K ω L j'} := by
    simpa only [ofPred_exists] using MeasurableSet.iUnion fun j' => measurableSet_good hK L j'
  refine (hall.inter ((measurableSet_good hK L j).inter ?_)).union (hall.compl.inter ?_)
  · exact MeasurableSet.biInter (to_countable _) fun i _ => (measurableSet_good hK L i).compl
  · exact MeasurableSet.const _

lemma measurableSet_idxList_eq (hK : HitsMeasurably K) (n : ℕ) (L : List ℕ) :
    MeasurableSet {ω | idxList K ω n = L} := by
  induction n generalizing L with
  | zero => exact MeasurableSet.const (([] : List ℕ) = L)
  | succ n ih =>
    have e : {ω | idxList K ω (n + 1) = L} =
        ⋃ L' : List ℕ, {ω | idxList K ω n = L'} ∩
          ((fun ω => nextIdx K ω L') ⁻¹' {j | L' ++ [j] = L}) := by
      ext ω
      simp only [idxList, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L', h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun L' =>
      (ih L').inter (measurable_nextIdx hK L' (to_countable _).measurableSet)

lemma measurable_center (hK : HitsMeasurably K) (n : ℕ) :
    Measurable fun ω => center K ω n := by
  have hidx : Measurable fun ω => nextIdx K ω (idxList K ω n) := by
    refine measurable_to_countable' fun j => ?_
    have e : (fun ω => nextIdx K ω (idxList K ω n)) ⁻¹' {j} =
        ⋃ L : List ℕ, {ω | idxList K ω n = L} ∩ ((fun ω => nextIdx K ω L) ⁻¹' {j}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L, h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun L =>
      (measurableSet_idxList_eq hK n L).inter (measurable_nextIdx hK L (measurableSet_singleton j))
  exact (measurable_of_countable _).comp hidx

/-- The selected centers form a Cauchy sequence converging to a point of `K ω`. -/
lemma exists_tendsto_center (hKc : ∀ ω, IsClosed (K ω)) (ω : Ω) (hK : (K ω).Nonempty) :
    ∃ p ∈ K ω, Tendsto (center K ω) atTop (𝓝 p) := by
  have hv : ∀ n, ∃ v ∈ K ω, v ∈ ballSet (idxList K ω (n + 1)) := fun n =>
    nonempty_inter_ballSet_idxList ω hK (n + 1)
  choose v hvK hvB using hv
  have hr : ∀ n, (0 : ℝ) ≤ (1 / 2) ^ n := fun n => by positivity
  -- `v p` lies within `2^{-n}` of `center n` for every `n ≤ p`
  have hclose : ∀ n p, n ≤ p → dist (v p) (center K ω n) ≤ (1 / 2 : ℝ) ^ n := fun n p hnp =>
    ballSet_idxList_subset ω (by omega) (hvB p)
  have hstep : ∀ n, dist (center K ω n) (center K ω (n + 1)) ≤ 4 / 2 / 2 ^ n := by
    intro n
    have h1 := hclose n (n + 1) (by omega)
    have h2 := hclose (n + 1) (n + 1) le_rfl
    have : dist (center K ω n) (center K ω (n + 1)) ≤ (1 / 2 : ℝ) ^ n + (1 / 2) ^ (n + 1) :=
      (dist_triangle _ (v (n + 1)) _).trans (by rw [dist_comm] at h1; exact add_le_add h1 h2)
    refine this.trans ?_
    have e1 : (1 / 2 : ℝ) ^ n = 1 / 2 ^ n := one_div_pow _ _
    have e2 : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 ^ n) / 2 := by rw [pow_succ, e1]; ring
    have e3 : (4 : ℝ) / 2 / 2 ^ n = 2 * (1 / 2 ^ n) := by ring
    rw [e1, e2, e3]
    have hp : 0 < 1 / (2 : ℝ) ^ n := by positivity
    linarith
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstep)
  refine ⟨p, ?_, hp⟩
  -- `p` is a limit of points `v n ∈ K ω`
  have hvp : Tendsto v atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim : Tendsto (fun n => (1 / 2 : ℝ) ^ n + dist (center K ω n) p) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).add (tendsto_iff_dist_tendsto_zero.1 hp)
      simpa using this
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
    exact (dist_triangle _ _ _).trans (add_le_add (hclose n n le_rfl) le_rfl)
  exact (hKc ω).mem_of_tendsto hvp (Eventually.of_forall hvK)

/-- Measurable selection for a random closed set that hits closed sets measurably. -/
theorem exists_measurable_selection_of_hits (hKc : ∀ ω, IsClosed (K ω))
    (hK : HitsMeasurably K) :
    ∃ P : Ω → V, Measurable P ∧ ∀ ω, (K ω).Nonempty → P ω ∈ K ω := by
  have hne : MeasurableSet {ω | (K ω).Nonempty} := by
    simpa using hK univ isClosed_univ
  let P' : ℕ → Ω → V := fun n ω => if (K ω).Nonempty then center K ω n else 0
  have hP'm : ∀ n, Measurable (P' n) := fun n =>
    Measurable.ite hne (measurable_center hK n) measurable_const
  have hconv : ∀ ω, ∃ q, Tendsto (fun n => P' n ω) atTop (𝓝 q) := by
    intro ω
    by_cases hω : (K ω).Nonempty
    · obtain ⟨p, -, hp⟩ := exists_tendsto_center hKc ω hω
      exact ⟨p, by simpa [P', hω] using hp⟩
    · exact ⟨0, by simp [P', hω]⟩
  let P : Ω → V := fun ω => limUnder atTop fun n => P' n ω
  have hP : Tendsto P' atTop (𝓝 P) :=
    tendsto_pi_nhds.2 fun ω => tendsto_nhds_limUnder (hconv ω)
  refine ⟨P, measurable_of_tendsto_metrizable hP'm hP, fun ω hω => ?_⟩
  obtain ⟨p, hpK, hp⟩ := exists_tendsto_center hKc ω hω
  have h1 : Tendsto (fun n => P' n ω) atTop (𝓝 p) := by simpa [P', hω] using hp
  have h2 : Tendsto (fun n => P' n ω) atTop (𝓝 (P ω)) := tendsto_pi_nhds.1 hP ω
  rwa [tendsto_nhds_unique h2 h1]

/-! ### The random set of normalized surviving vectors -/

/-- Unit vectors satisfying the constraints with the bound `M`. -/
def unitSurvive (g : ι → V →L[ℝ] ℝ) (c : ι → ℝ) (M : ℝ) : Set V :=
  sphere (0 : V) 1 ∩ {v | ∀ k, |g k v| ≤ M * c k}

lemma isClosed_unitSurvive (g : ι → V →L[ℝ] ℝ) (c : ι → ℝ) (M : ℝ) :
    IsClosed (unitSurvive g c M) := by
  refine isClosed_sphere.inter ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun k => isClosed_le ((g k).continuous.abs) continuous_const

/-- Hitting a closed set is a measurable event for `unitSurvive`. -/
lemma measurableSet_unitSurvive_hits [Countable ι] (g : ι → Ω → V →L[ℝ] ℝ) (c : ι → ℝ)
    (hg : ∀ k v, Measurable fun ω => g k ω v) (M : ℝ) {Q : Set V} (hQ : IsClosed Q) :
    MeasurableSet {ω | (unitSurvive (fun k => g k ω) c M ∩ Q).Nonempty} := by
  set S : Set V := sphere (0 : V) 1 ∩ Q
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_right hQ
  -- the constraints indexed by a finite set
  let t : Ω → Finset ι → Set V := fun ω F => S ∩ {v | ∀ k ∈ F, |g k ω v| ≤ M * c k}
  have ht_closed : ∀ ω F, IsClosed (t ω F) := by
    intro ω F
    refine (isClosed_sphere.inter hQ).inter ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le ((g k ω).continuous.abs) continuous_const
  have hiff : ∀ ω, (unitSurvive (fun k => g k ω) c M ∩ Q).Nonempty ↔ ∀ F, (t ω F).Nonempty := by
    intro ω
    constructor
    · rintro ⟨v, ⟨hv1, hv2⟩, hvQ⟩ F
      exact ⟨v, ⟨hv1, hvQ⟩, fun k _ => hv2 k⟩
    · intro H
      have hdir : Directed (fun x1 x2 => x1 ⊇ x2) (t ω) := by
        intro F G
        refine ⟨F ∪ G, ?_, ?_⟩ <;> rintro v ⟨hv1, hv2⟩ <;>
          exact ⟨hv1, fun k hk => hv2 k (by simp [hk])⟩
      obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (t ω) hdir H
        (fun F => hS.of_isClosed_subset (ht_closed ω F) inter_subset_left) (ht_closed ω)
      simp only [mem_iInter] at hv
      refine ⟨v, ⟨(hv ∅).1.1, fun k => (hv {k}).2 k (by simp)⟩, (hv ∅).1.2⟩
  -- a countable dense subset of `S`
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_subtype S).exists_countable_dense_subset
  -- the total excess over the bounds on `F`
  let Φ : Ω → Finset ι → V → ℝ := fun ω F v => ∑ k ∈ F, max (|g k ω v| - M * c k) 0
  have hΦc : ∀ ω F, Continuous (Φ ω F) := fun ω F =>
    continuous_finsetSum _ fun k _ =>
      (((g k ω).continuous.abs).sub continuous_const).max continuous_const
  have hΦm : ∀ F v, Measurable fun ω => Φ ω F v := fun F v =>
    Finset.measurable_sum _ fun k _ =>
      ((continuous_abs.measurable.comp (hg k v)).sub_const _).max measurable_const
  have hΦ0 : ∀ ω F v, 0 ≤ Φ ω F v := fun ω F v =>
    Finset.sum_nonneg fun k _ => le_max_right _ _
  have hfin : ∀ ω F, (t ω F).Nonempty ↔ ∀ j : ℕ, ∃ v ∈ D, Φ ω F v < 1 / (j + 1) := by
    intro ω F
    constructor
    · rintro ⟨v, hvS, hvF⟩ j
      have hv0 : Φ ω F v = 0 :=
        Finset.sum_eq_zero fun k hk => max_eq_right (by linarith [hvF k hk])
      obtain ⟨δ, hδ, hδΦ⟩ := Metric.continuousAt_iff.1 (hΦc ω F).continuousAt (1 / (j + 1))
        (by positivity)
      obtain ⟨w, hwD, hw⟩ := Metric.mem_closure_iff.1 (hSD hvS) δ hδ
      refine ⟨w, hwD, ?_⟩
      have := hδΦ (by rw [dist_comm]; exact hw)
      rw [Real.dist_eq, hv0, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    · intro H
      obtain ⟨w, hwD, -⟩ := H 0
      obtain ⟨v₀, hv₀S, hv₀⟩ := hS.exists_isMinOn ⟨w, hDS hwD⟩ (hΦc ω F).continuousOn
      have hle : Φ ω F v₀ ≤ 0 := by
        by_contra hpos
        push Not at hpos
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hpos
        obtain ⟨u, huD, hu⟩ := H j
        exact absurd ((hv₀ (hDS huD)).trans_lt hu) (not_lt.2 hj.le)
      have hzero : Φ ω F v₀ = 0 := le_antisymm hle (hΦ0 ω F v₀)
      refine ⟨v₀, hv₀S, fun k hk => ?_⟩
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => le_max_right _ _)).1 hzero k hk
      have h' := le_max_left (|g k ω v₀| - M * c k) 0
      rw [this] at h'
      linarith
  have e : {ω | (unitSurvive (fun k => g k ω) c M ∩ Q).Nonempty} =
      ⋂ F : Finset ι, ⋂ j : ℕ, ⋃ v ∈ D, {ω | Φ ω F v < 1 / (j + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop, hiff, hfin]
  rw [e]
  exact MeasurableSet.iInter fun F => MeasurableSet.iInter fun j =>
    MeasurableSet.biUnion hDc fun v _ => measurableSet_lt (hΦm F v) measurable_const

/-- **Measurable selection.** For countably many random linear constraints with nonnegative
bounds, there is a measurable choice of a nonzero vector that lies in the surviving subspace
whenever that subspace is nonzero. -/
theorem exists_measurable_selection [Countable ι] [Nontrivial V]
    (g : ι → Ω → V →L[ℝ] ℝ) (c : ι → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hg : ∀ k v, Measurable fun ω => g k ω v) :
    ∃ P : Ω → V, Measurable P ∧ (∀ ω, P ω ≠ 0) ∧
      ∀ ω, survive (fun k => g k ω) c ≠ ⊥ → P ω ∈ survive (fun k => g k ω) c := by
  -- the least natural bound for which a unit vector survives
  let good : ℕ → Ω → Prop := fun M ω => (unitSurvive (fun k => g k ω) c M).Nonempty
  have hgood : ∀ M, MeasurableSet {ω | good M ω} := fun M => by
    simpa [good] using measurableSet_unitSurvive_hits g c hg M isClosed_univ
  let Mf : Ω → ℕ := fun ω => if h : ∃ M, good M ω then Nat.find h else 0
  have hMf : Measurable Mf := by
    refine measurable_to_countable' fun n => ?_
    have e : Mf ⁻¹' {n} = ({ω | ∃ M, good M ω} ∩ ({ω | good n ω} ∩
        ⋂ i ∈ Finset.range n, {ω | ¬ good i ω})) ∪ ({ω | ¬ ∃ M, good M ω} ∩ {_ω | 0 = n}) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, Mf, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_iInter, Finset.mem_range]
      by_cases hex : ∃ M, good M ω
      · rw [dite_eq_left hex, Nat.find_eq_iff]
        simp [hex]
      · rw [dite_eq_right hex]
        simp [hex]
    rw [e]
    have hall : MeasurableSet {ω | ∃ M, good M ω} := by
      simpa only [ofPred_exists] using MeasurableSet.iUnion hgood
    exact (hall.inter ((hgood n).inter (MeasurableSet.biInter (to_countable _)
      fun i _ => (hgood i).compl))).union (hall.compl.inter (MeasurableSet.const _))
  let K : Ω → Set V := fun ω => unitSurvive (fun k => g k ω) c (Mf ω)
  have hKc : ∀ ω, IsClosed (K ω) := fun ω => isClosed_unitSurvive _ _ _
  have hKm : HitsMeasurably K := by
    intro Q hQ
    have e : {ω | (K ω ∩ Q).Nonempty} =
        ⋃ M : ℕ, (Mf ⁻¹' {M}) ∩ {ω | (unitSurvive (fun k => g k ω) c M ∩ Q).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, K]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨M, h1, h2⟩ => h1 ▸ h2⟩
    rw [e]
    exact MeasurableSet.iUnion fun M =>
      (hMf (measurableSet_singleton M)).inter (measurableSet_unitSurvive_hits g c hg M hQ)
  obtain ⟨P₀, hP₀m, hP₀K⟩ := exists_measurable_selection_of_hits hKc hKm
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hKne : MeasurableSet {ω | (K ω).Nonempty} := by simpa using hKm univ isClosed_univ
  refine ⟨fun ω => if (K ω).Nonempty then P₀ ω else u, Measurable.ite hKne hP₀m measurable_const,
    fun ω => ?_, fun ω hω => ?_⟩
  · by_cases h : (K ω).Nonempty
    · simp only [h, ite_true]
      intro h0
      have := (hP₀K ω h).1
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    · simpa [h] using hu
  · -- a nonzero surviving vector, normalized, survives with some natural bound
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨M₀, hM₀⟩ := hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hex : ∃ M, good M ω := by
      refine ⟨⌈‖v‖⁻¹ * M₀⌉₊, ‖v‖⁻¹ • v, ?_, fun k => ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
      · calc |g k ω (‖v‖⁻¹ • v)| = ‖v‖⁻¹ * |g k ω v| := by
              rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hnv)]
          _ ≤ ‖v‖⁻¹ * (M₀ * c k) := mul_le_mul_of_nonneg_left (hM₀ k) (inv_pos.2 hnv).le
          _ = (‖v‖⁻¹ * M₀) * c k := by ring
          _ ≤ (⌈‖v‖⁻¹ * M₀⌉₊ : ℝ) * c k := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hc k)
    have hKω : (K ω).Nonempty := by
      simp only [K, Mf, dite_eq_left hex]
      exact Nat.find_spec hex
    simp only [hKω, ite_true]
    exact ⟨(Mf ω : ℝ), (hP₀K ω hKω).2⟩

end Selection

/-! ### The elimination -/

section Elimination

variable {Ω : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace V] [BorelSpace V]

/-- A finite intersection of surviving subspaces is the surviving subspace of all the
constraints together (uses nonnegative bounds to take a common `M`). -/
lemma iInf_survive_eq (f : ℕ → ℕ → V →L[ℝ] ℝ) (c : ℕ → ℕ → ℝ) (hc : ∀ i k, 0 ≤ c i k) (h : ℕ) :
    (⨅ i ∈ Finset.range h, survive (f i) (c i)) =
      survive (fun p : {p : ℕ × ℕ // p.1 < h} => f p.1.1 p.1.2) (fun p => c p.1.1 p.1.2) := by
  ext v
  simp only [Submodule.mem_iInf, Finset.mem_range, mem_survive]
  constructor
  · intro H
    choose! M hM using H
    refine ⟨∑ i ∈ Finset.range h, |M i|, fun ⟨⟨i, k⟩, hi⟩ => ?_⟩
    calc |f i k v| ≤ M i * c i k := hM i hi k
      _ ≤ |M i| * c i k := mul_le_mul_of_nonneg_right (le_abs_self _) (hc i k)
      _ ≤ (∑ j ∈ Finset.range h, |M j|) * c i k :=
          mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_range.2 hi)) (hc i k)
  · rintro ⟨M, hM⟩ i hi
    exact ⟨M, fun k => hM ⟨⟨i, k⟩, hi⟩⟩

/-- **Elimination of directions** (the paper, proof of Proposition 6.1). Let the
constraints of step `h` be measurable for `𝓕 (h+1)`, with nonnegative bounds. Suppose that every
never-zero direction measurable for `𝓕 h` almost surely violates the constraints of step `h`
(the role of Lemma 6.3). Then almost surely no nonzero vector satisfies the constraints of the
first `dim V` steps. -/
theorem ae_iInf_survive_eq_bot {μ : Measure Ω} (𝓕 : ℕ → MeasurableSpace Ω) (h𝓕 : Monotone 𝓕)
    (f : ℕ → ℕ → Ω → V →L[ℝ] ℝ) (c : ℕ → ℕ → ℝ) (hc : ∀ h k, 0 ≤ c h k)
    (hf : ∀ h k v, Measurable[𝓕 (h + 1)] fun ω => f h k ω v)
    (hkill : ∀ h, ∀ P : Ω → V, Measurable[𝓕 h] P → (∀ ω, P ω ≠ 0) →
      ∀ᵐ ω ∂μ, P ω ∉ survive (fun k => f h k ω) (c h)) :
    ∀ᵐ ω ∂μ, (⨅ h ∈ Finset.range (Module.finrank ℝ V), survive (fun k => f h k ω) (c h)) = ⊥ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Eventually.of_forall fun ω => Subsingleton.elim _ _
  -- the selected directions
  have hsel : ∀ h, ∃ P : Ω → V, Measurable[𝓕 h] P ∧ (∀ ω, P ω ≠ 0) ∧ ∀ ω,
      (⨅ i ∈ Finset.range h, survive (fun k => f i k ω) (c i)) ≠ ⊥ →
        P ω ∈ ⨅ i ∈ Finset.range h, survive (fun k => f i k ω) (c i) := by
    intro h
    have hm : ∀ (p : {p : ℕ × ℕ // p.1 < h}) v,
        Measurable[𝓕 h] fun ω => f p.1.1 p.1.2 ω v := fun p v =>
      (hf p.1.1 p.1.2 v).mono (h𝓕 (by omega)) le_rfl
    obtain ⟨P, hPm, hP0, hPmem⟩ := exists_measurable_selection (m := 𝓕 h)
      (fun (p : {p : ℕ × ℕ // p.1 < h}) ω => f p.1.1 p.1.2 ω) (fun p => c p.1.1 p.1.2)
      (fun p => hc _ _) hm
    refine ⟨P, hPm, hP0, fun ω hω => ?_⟩
    have e := iInf_survive_eq (fun i k => f i k ω) c hc h
    rw [e] at hω ⊢
    exact hPmem ω hω
  choose P hPm hP0 hPmem using hsel
  have hae : ∀ᵐ ω ∂μ, ∀ h, P h ω ∉ survive (fun k => f h k ω) (c h) :=
    ae_all_iff.2 fun h => hkill h (P h) (hPm h) (hP0 h)
  filter_upwards [hae] with ω hω
  set E : ℕ → Submodule ℝ V := fun h => ⨅ i ∈ Finset.range h, survive (fun k => f i k ω) (c i)
  have hEsucc : ∀ h, E (h + 1) = survive (fun k => f h k ω) (c h) ⊓ E h := fun h => by
    simp only [E, Finset.range_add_one, Finset.iInf_insert]
  -- the dimension drops at every step where `E h ≠ ⊥`
  have key : ∀ h, E h = ⊥ ∨ Module.finrank ℝ (E h) + h ≤ Module.finrank ℝ V := by
    intro h
    induction h with
    | zero =>
      right
      have hE0 : E 0 = ⊤ := eq_top_iff.2 fun v _ => by simp [E]
      rw [hE0, finrank_top, add_zero]
    | succ h ih =>
      rcases ih with ih | ih
      · left
        rw [hEsucc, ih, inf_bot_eq]
      · by_cases hE : E h = ⊥
        · left
          rw [hEsucc, hE, inf_bot_eq]
        · right
          have hlt : E (h + 1) < E h := by
            rw [hEsucc]
            refine lt_of_le_of_ne inf_le_right fun heq => hω h ?_
            have hmem : P h ω ∈ E h := hPmem h ω hE
            rw [← heq] at hmem
            exact (Submodule.mem_inf.1 hmem).1
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
  rcases key (Module.finrank ℝ V) with H | H
  · exact H
  · have H' : Module.finrank ℝ (E (Module.finrank ℝ V)) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 H'

end Elimination

end LocalSigns

import LocalSigns.Interfaces5a
import LocalSigns.Sampling

set_option autoImplicit false

/-!
# Block T of round 5a: the end of §7

* `sampleTransfer : SampleTransfer`: from the auxiliary weights of `lemma_4_1` to the original
  samples, using `kronecker_primeDisc` for the prime sample.
* `blocksFromWindows : BlocksFromWindows`: (2.8) from (2.7), by the dyadic blocks
  `windowI 1 2 (2^h T₋)`, `h < J`, the worst block `h*(X)` (whose scale is admissible), Markov's
  inequality for the number of bad blocks, and superadditivity along the ordered blocks.
-/

namespace LocalSigns

open Real Filter Topology Set Finset Classical
open scoped ENNReal

noncomputable section

namespace Transfer

/-- The image of the bad sample points under `toAux` lies in the bad part of `auxRange`. -/
lemma image_subset (s : Sample) (Bad : ℝ → (ℕ → ℤ) → Prop)
    (hBad : ∀ (X : ℝ) (χ χ' : ℕ → ℤ), (∀ n : ℕ, 1 ≤ n → χ n = χ' n) → (Bad X χ ↔ Bad X χ'))
    {X : ℝ} (hX : 2 ≤ X) :
    ((s.points X).filter (fun P : ℤ => Bad X (s.char P))).image s.toAux ⊆
      (auxRange X).filter (fun D : ℤ => Bad X (fun n : ℕ => kronecker D n)) := by
  intro D hD
  obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hD
  rw [Finset.mem_filter] at hP ⊢
  obtain ⟨hPpts, hPbad⟩ := hP
  cases s with
  | disc σ =>
    exact ⟨points_disc_subset_auxRange σ X hPpts, hPbad⟩
  | prime M a hM ha =>
    simp only [Sample.points, Finset.mem_filter, Finset.mem_Icc] at hPpts
    obtain ⟨⟨hP0, hPfl⟩, hPprime, hXP, hP2X, -⟩ := hPpts
    have hPabs : |(Sample.prime M a hM ha).toAux P| = |P| := abs_toAux_prime P
    have hPabs' : |P| = P := abs_of_nonneg hP0
    refine ⟨?_, ?_⟩
    · simp only [auxRange, Finset.mem_filter, Finset.mem_Icc]
      have hmem : -⌊2 * X⌋ ≤ (Sample.prime M a hM ha).toAux P ∧
          (Sample.prime M a hM ha).toAux P ≤ ⌊2 * X⌋ := by
        rw [← abs_le, hPabs, hPabs']; exact hPfl
      refine ⟨hmem, ?_, ?_⟩
      · rw [hPabs, hPabs']; exact_mod_cast hXP
      · rw [← Int.cast_abs, hPabs, hPabs']; exact hP2X
    · have hPnat : ((P.toNat : ℕ) : ℤ) = P := Int.toNat_of_nonneg hP0
      have hP2 : P.toNat ≠ 2 := by
        intro h
        have : (P : ℝ) = 2 := by
          have : P = 2 := by rw [← hPnat, h]; rfl
          exact_mod_cast this
        linarith
      refine (hBad X _ _ ?_).1 hPbad
      intro n hn
      have hk := kronecker_primeDisc P.toNat hPprime hP2 n hn
      rw [hPnat] at hk
      show jacobiSym (n : ℤ) P.toNat = kronecker (if P % 4 = 1 then P else -P) n
      rw [hk]


/-- Superadditivity along the dyadic blocks: the blocks `windowI 1 2 (2^h t)`, `h < n`, are
ordered (block `h + 1` lies to the left of block `h`), and together lie in
`(e^{-2^n t}, e^{-t})`. -/
lemma sum_blocks_le (G : Set ℝ → ℕ∞)
    (hmono : ∀ I J : Set ℝ, I ⊆ J → G I ≤ G J)
    (hsup : ∀ I J : Set ℝ, (∀ x ∈ I, ∀ y ∈ J, x < y) → G I + G J ≤ G (I ∪ J))
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∑ h ∈ Finset.range n, G (windowI 1 2 (2 ^ h * t)) ≤
      G (Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm]
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hord : ∀ x ∈ windowI 1 2 (2 ^ n * t),
        ∀ y ∈ Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t)), x < y := by
      intro x hx y hy
      simp only [windowI, one_mul, Set.mem_Ioo] at hx hy
      exact hx.2.trans hy.1
    have hsub : windowI 1 2 (2 ^ n * t) ∪ Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t)) ⊆
        Ioo (Real.exp (-(2 ^ (n + 1) * t))) (Real.exp (-t)) := by
      have hnt : 0 ≤ 2 ^ n * t := by positivity
      have e1 : Real.exp (-(2 ^ (n + 1) * t)) ≤ Real.exp (-(2 ^ n * t)) :=
        Real.exp_le_exp.2 (by rw [pow_succ]; nlinarith)
      have e2 : Real.exp (-(2 ^ n * t)) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by nlinarith)
      have e3 : 2 * (2 ^ n * t) = 2 ^ (n + 1) * t := by ring
      intro x hx
      simp only [windowI, Set.mem_union, Set.mem_Ioo, one_mul, e3] at hx ⊢
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, h2.trans_le e2⟩
      · exact ⟨e1.trans_lt h1, h2⟩
    calc G (windowI 1 2 (2 ^ n * t)) + ∑ h ∈ Finset.range n, G (windowI 1 2 (2 ^ h * t))
        ≤ G (windowI 1 2 (2 ^ n * t)) + G (Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t))) := by
          gcongr
      _ ≤ G (windowI 1 2 (2 ^ n * t) ∪ Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t))) :=
          hsup _ _ hord
      _ ≤ G (Ioo (Real.exp (-(2 ^ (n + 1) * t))) (Real.exp (-t))) := hmono _ _ hsub

/-- The good blocks (count `> B`) contribute at least `B + 1` each. -/
lemma card_good_mul_le (G : Set ℝ → ℕ∞)
    (hmono : ∀ I J : Set ℝ, I ⊆ J → G I ≤ G J)
    (hsup : ∀ I J : Set ℝ, (∀ x ∈ I, ∀ y ∈ J, x < y) → G I + G J ≤ G (I ∪ J))
    {t : ℝ} (ht : 0 ≤ t) (n B : ℕ) (W : Set ℝ)
    (hW : Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t)) ⊆ W) (p : ℕ → Prop)
    (hp : ∀ h : ℕ, ¬ p h → (B : ℕ∞) < G (windowI 1 2 (2 ^ h * t))) :
    ((((Finset.range n).filter (fun h : ℕ => ¬ p h)).card * (B + 1) : ℕ) : ℕ∞) ≤ G W := by
  calc ((((Finset.range n).filter (fun h : ℕ => ¬ p h)).card * (B + 1) : ℕ) : ℕ∞)
      = ((Finset.range n).filter (fun h : ℕ => ¬ p h)).card • ((B : ℕ∞) + 1) := by
        rw [nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ h ∈ (Finset.range n).filter (fun h : ℕ => ¬ p h), G (windowI 1 2 (2 ^ h * t)) := by
        apply Finset.card_nsmul_le_sum
        intro h hh
        rw [Finset.mem_filter] at hh
        exact Order.add_one_le_of_lt (hp h hh.2)
    _ ≤ ∑ h ∈ Finset.range n, G (windowI 1 2 (2 ^ h * t)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ G (Ioo (Real.exp (-(2 ^ n * t))) (Real.exp (-t))) := sum_blocks_le G hmono hsup ht n
    _ ≤ G W := hmono _ _ hW

/-- At most half the blocks bad means at least half good. -/
lemma half_good (n : ℕ) (p : ℕ → Prop) (h2 : 2 * ((Finset.range n).filter p).card ≤ n) :
    n ≤ 2 * ((Finset.range n).filter (fun h : ℕ => ¬ p h)).card := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n) p
  rw [Finset.card_range] at this
  omega

/-- Markov's inequality for the number of bad blocks, against the worst block `k`. -/
lemma proportion_le_two_mul (S : Finset ℤ) (n : ℕ) (hn : 0 < n) (bad : ℤ → ℕ → Prop)
    (E : ℤ → Prop) (hE : ∀ D ∈ S, E D → n < 2 * ((Finset.range n).filter (bad D)).card)
    (k : ℕ) (hk : ∀ h ∈ Finset.range n,
      proportion S (fun D : ℤ => bad D h) ≤ proportion S (fun D : ℤ => bad D k)) :
    proportion S E ≤ 2 * proportion S (fun D : ℤ => bad D k) := by
  unfold proportion at hk ⊢
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · simp [h0]
  have hposR : (0 : ℝ) < S.card := by exact_mod_cast hpos
  have hk' : ∀ h ∈ Finset.range n,
      (S.filter (fun D : ℤ => bad D h)).card ≤ (S.filter (fun D : ℤ => bad D k)).card := by
    intro h hh
    have := hk h hh
    rw [div_le_div_iff_of_pos_right hposR] at this
    exact_mod_cast this
  have hsum : ∑ D ∈ S, ((Finset.range n).filter (bad D)).card =
      ∑ h ∈ Finset.range n, (S.filter (fun D : ℤ => bad D h)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : n * (S.filter E).card ≤ 2 * ∑ D ∈ S, ((Finset.range n).filter (bad D)).card := by
    calc n * (S.filter E).card = ∑ D ∈ S.filter E, n := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ D ∈ S.filter E, 2 * ((Finset.range n).filter (bad D)).card :=
          Finset.sum_le_sum fun (D : ℤ) (hD : D ∈ S.filter E) => by
            rw [Finset.mem_filter] at hD; exact (hE D hD.1 hD.2).le
      _ ≤ ∑ D ∈ S, 2 * ((Finset.range n).filter (bad D)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 2 * ∑ D ∈ S, ((Finset.range n).filter (bad D)).card := by rw [Finset.mul_sum]
  have h2 : ∑ h ∈ Finset.range n, (S.filter (fun D : ℤ => bad D h)).card ≤
      n * (S.filter (fun D : ℤ => bad D k)).card := by
    calc ∑ h ∈ Finset.range n, (S.filter (fun D : ℤ => bad D h)).card
        ≤ ∑ _h ∈ Finset.range n, (S.filter (fun D : ℤ => bad D k)).card := Finset.sum_le_sum hk'
      _ = n * (S.filter (fun D : ℤ => bad D k)).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h3 : (S.filter E).card ≤ 2 * (S.filter (fun D : ℤ => bad D k)).card := by
    have : n * (S.filter E).card ≤ n * (2 * (S.filter (fun D : ℤ => bad D k)).card) := by
      rw [hsum] at h1
      calc n * (S.filter E).card ≤ 2 * (n * (S.filter (fun D : ℤ => bad D k)).card) :=
            h1.trans (Nat.mul_le_mul_left 2 h2)
        _ = n * (2 * (S.filter (fun D : ℤ => bad D k)).card) := by ring
    exact Nat.le_of_mul_le_mul_left this hn
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ hposR.le
  exact_mod_cast h3

/-- The final count: `G (B + 1) > B' ℓ` and `G (B + 1) > 0`, so the event fails. -/
lemma not_le_ofReal {B' ℓ : ℝ} {B J G : ℕ} (hB : 2 * |B'| + 1 ≤ (B : ℝ))
    (hℓ : |B'| + 1 ≤ ℓ) (hJ : ℓ < (J : ℝ) + 1) (hG : J ≤ 2 * G) :
    ¬ ((((G * (B + 1) : ℕ) : ℕ∞) : ℝ≥0∞) ≤ ENNReal.ofReal (B' * ℓ)) := by
  intro h
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff'] at h
  have hG' : (J : ℝ) ≤ 2 * (G : ℝ) := by exact_mod_cast hG
  have habs : B' * ℓ ≤ |B'| * ℓ := mul_le_mul_of_nonneg_right (le_abs_self B') (by
    linarith [abs_nonneg B'])
  have hB0 : (0 : ℝ) ≤ |B'| := abs_nonneg B'
  have key : |B'| * ℓ < (G : ℝ) * ((B : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hB (by linarith : (0 : ℝ) ≤ ℓ - 1)]
  push_cast at h
  rcases h with h | h
  · linarith
  · nlinarith [mul_nonneg hB0 (by linarith : (0 : ℝ) ≤ ℓ)]

end Transfer

open Transfer in
/-- **`SampleTransfer`**: from the auxiliary weights of `Lemma_4_1` to the original samples. -/
theorem sampleTransfer : SampleTransfer := by
  intro s Bad hBad hw
  obtain ⟨C₀, C₁, X₀, hL⟩ := lemma_4_1 s
  let w : ℝ → ℤ → ℝ := fun X : ℝ =>
    if h : X₀ ≤ X then Classical.choose (hL X h) else fun _ : ℤ => 0
  have hwX : ∀ X : ℝ, X₀ ≤ X → IsAuxMeasure X C₀ (w X) ∧
      ∀ E : Finset ℤ, E ⊆ s.points X →
        ((E.card : ℝ) / ((s.points X).card : ℝ)) ≤ C₁ * ∑ D ∈ E.image s.toAux, w X D := by
    intro X hX
    simp only [w, hX, ↓reduceDIte]
    exact Classical.choose_spec (hL X hX)
  have hAux : ∀ᶠ X : ℝ in atTop, IsAuxMeasure X C₀ (w X) :=
    (eventually_ge_atTop X₀).mono fun (X : ℝ) (hX : X₀ ≤ X) => (hwX X hX).1
  have hlim := hw C₀ w hAux
  have hlim' : Tendsto (fun X : ℝ => |C₁| * ∑ D ∈ (auxRange X).filter
      (fun D : ℤ => Bad X (fun n : ℕ => kronecker D n)), w X D) atTop (𝓝 0) := by
    simpa using hlim.const_mul |C₁|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
  · exact Eventually.of_forall fun X : ℝ => by unfold proportion; positivity
  · filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (2 : ℝ)] with X hX0 hX2
    obtain ⟨haux, hdom⟩ := hwX X hX0
    have hE := hdom ((s.points X).filter (fun P : ℤ => Bad X (s.char P)))
      (Finset.filter_subset _ _)
    have hnn : 0 ≤ ∑ D ∈ ((s.points X).filter (fun P : ℤ => Bad X (s.char P))).image s.toAux,
        w X D := Finset.sum_nonneg fun (D : ℤ) (_ : D ∈ _) => haux.1 D
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := w X)
      (image_subset s Bad hBad hX2) (fun (D : ℤ) (_ : D ∈ _) (_ : D ∉ _) => haux.1 D)
    calc proportion (s.points X) (fun P : ℤ => Bad X (s.char P))
        ≤ C₁ * ∑ D ∈ ((s.points X).filter (fun P : ℤ => Bad X (s.char P))).image s.toAux,
            w X D := hE
      _ ≤ |C₁| * ∑ D ∈ ((s.points X).filter (fun P : ℤ => Bad X (s.char P))).image s.toAux,
            w X D := mul_le_mul_of_nonneg_right (le_abs_self C₁) hnn
      _ ≤ |C₁| * ∑ D ∈ (auxRange X).filter
            (fun D : ℤ => Bad X (fun n : ℕ => kronecker D n)), w X D :=
          mul_le_mul_of_nonneg_left hsub (abs_nonneg C₁)

open Transfer in
/-- **`BlocksFromWindows`**: (2.8) from (2.7), by dyadic blocks, the worst block and Markov's
inequality. -/
theorem blocksFromWindows : BlocksFromWindows := by
  intro S g hmono hsup hwin Tm Tp hTm hTp hratio B'
  have hℓlim : Tendsto (fun X : ℝ => Real.log (Tp X / Tm X)) atTop atTop :=
    Real.tendsto_log_atTop.comp hratio
  set J : ℝ → ℕ := fun X : ℝ => ⌊Real.log (Tp X / Tm X) / Real.log 2⌋₊ with hJdef
  set B : ℕ := ⌈2 * |B'|⌉₊ + 1 with hBdef
  have hB : 2 * |B'| + 1 ≤ (B : ℝ) := by
    rw [hBdef]; push_cast
    linarith [Nat.le_ceil (2 * |B'|)]
  have hex : ∀ X : ℝ, ∃ k ∈ Finset.range (J X + 1), ∀ h ∈ Finset.range (J X + 1),
      proportion (S X) (fun D : ℤ => g X D (windowI 1 2 (2 ^ h * Tm X)) ≤ (B : ℕ∞)) ≤
        proportion (S X) (fun D : ℤ => g X D (windowI 1 2 (2 ^ k * Tm X)) ≤ (B : ℕ∞)) :=
    fun X : ℝ => Finset.exists_max_image _ _ ⟨0, by simp⟩
  choose hs hs_mem hs_max using hex
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- the dyadic blocks fill at most `(e^{-T₊}, e^{-T₋})`
  have hpowle : ∀ X : ℝ, 0 < Tm X → 0 < Tp X / Tm X → 0 ≤ Real.log (Tp X / Tm X) →
      2 ^ J X * Tm X ≤ Tp X := by
    intro X h1 h2 h3
    have hJle : (J X : ℝ) ≤ Real.log (Tp X / Tm X) / Real.log 2 :=
      Nat.floor_le (div_nonneg h3 hlog2.le)
    have hJlog : (J X : ℝ) * Real.log 2 ≤ Real.log (Tp X / Tm X) := (le_div_iff₀ hlog2).1 hJle
    have h2J : (2 : ℝ) ^ J X ≤ Tp X / Tm X := by
      rw [← Real.log_le_log_iff (by positivity) h2, Real.log_pow]
      exact hJlog
    rw [le_div_iff₀ h1] at h2J
    exact h2J
  -- the scale of the worst block is admissible
  have hadm : Admissible (fun X : ℝ => 2 ^ hs X * Tm X) := by
    refine ⟨?_, ?_⟩
    · refine tendsto_atTop_mono' atTop ?_ hTm
      filter_upwards [hTm.eventually_gt_atTop 0] with X hX
      exact le_mul_of_one_le_left hX.le (one_le_pow₀ (by norm_num))
    · filter_upwards [hTm.eventually_gt_atTop 0, hratio.eventually_gt_atTop 0,
        hℓlim.eventually_ge_atTop 0, hTp] with X h1 h2 h3 h4
      have hle : hs X ≤ J X := Nat.lt_succ_iff.1 (Finset.mem_range.1 (hs_mem X))
      calc (2 : ℝ) ^ hs X * Tm X ≤ 2 ^ J X * Tm X :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) h1.le
        _ ≤ Tp X := hpowle X h1 h2 h3
        _ ≤ Real.log X / Real.log (Real.log X) ^ 2 := h4
  have hlim := (hwin (fun X : ℝ => 2 ^ hs X * Tm X) hadm B).const_mul 2
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun X : ℝ => by unfold proportion; positivity
  filter_upwards [hTm.eventually_gt_atTop 0, hratio.eventually_gt_atTop 0,
    hℓlim.eventually_ge_atTop (|B'| + 1)] with X h1 h2 h3
  have h3' : 0 ≤ Real.log (Tp X / Tm X) := by linarith [abs_nonneg B']
  have hJlt : Real.log (Tp X / Tm X) < (J X : ℝ) + 1 :=
    (le_div_self h3' hlog2 hlog2').trans_lt (Nat.lt_floor_add_one _)
  have hJpos : 0 < J X := by
    have : (0 : ℝ) < J X := by linarith [abs_nonneg B']
    exact_mod_cast this
  have hW : Ioo (Real.exp (-(2 ^ J X * Tm X))) (Real.exp (-Tm X)) ⊆
      Ioo (Real.exp (-Tp X)) (Real.exp (-Tm X)) :=
    Ioo_subset_Ioo_left (Real.exp_le_exp.2 (by linarith [hpowle X h1 h2 h3']))
  refine proportion_le_two_mul (S X) (J X) hJpos
    (fun (D : ℤ) (h : ℕ) => g X D (windowI 1 2 (2 ^ h * Tm X)) ≤ (B : ℕ∞)) _ ?_ (hs X)
    (fun (h : ℕ) (hh : h ∈ Finset.range (J X)) => hs_max X h
      (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hh))))
  intro D _ hE
  by_contra hcon
  rw [not_lt] at hcon
  have hG := card_good_mul_le (g X D) (hmono X D) (hsup X D) h1.le (J X) B _ hW
    (fun h : ℕ => g X D (windowI 1 2 (2 ^ h * Tm X)) ≤ (B : ℕ∞)) 
    (fun (h : ℕ) (hh : ¬ g X D (windowI 1 2 (2 ^ h * Tm X)) ≤ (B : ℕ∞)) => not_le.1 hh)
  exact not_le_ofReal hB h3 hJlt (half_good (J X) _ hcon) ((ENat.toENNReal_le.2 hG).trans hE)

end

end LocalSigns

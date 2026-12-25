import LocalSigns.Interfaces5b
import LocalSigns.ZetaOrth

set_option autoImplicit false

/-!
# Theorem 1.2 from Theorem 2.1 (round 5b, block M2)

§3.3 of the paper, "Deduction of Theorem 1.2 from Theorem 2.1". The data are one real
index `λ = 1` and the kernels `K₁(t) = √t 1_{(0,1]}(t)`, `K₂(t) = √t e^{-t}` of
`SanityKernels.lean`; their hypotheses are `SharpSmooth.hyp` (`ZetaOrth.lean`).

* `sharpSmoothCoords : SharpSmoothCoords`: for `x > 0`,
  `u · U_χ(x) = √x (Re u₁ S_χ(1/x) + Re u₂ A_χ(1/x))`. The `K₁` series has finite support
  (`n x ≤ 1`); the `K₂` series is moved through `tsum_mul_left` and `Complex.ofReal_tsum`, which
  need no summability.
* `theorem_1_2 : Theorem_2_1 → Theorem_1_2`. A pair `(u, v) ≠ 0` gives the real nonzero
  direction `dirOf (u, v)`; at `x = 1/y` the factor `√x > 0` is removed and the inversion maps
  `I_T` decreasingly onto `J_T`, so the counts agree. For the integer points, the assertion is
  applied on `(c', d') = (c + (d-c)/3, d - (d-c)/3)` with the direction `(1, 0)`, and each point
  `y` is replaced by `⌊y⌋₊`, which lies in `J_T` once `(c' - c) T ≥ 1`.

`Theorem_2_1` is used only as a hypothesis.
-/

namespace LocalSigns

open Real Set Filter Topology Classical

noncomputable section

namespace Theorem12

open SharpSmooth

/-! ### The coordinates of §3.3 -/

/-- `∑_{n < N} f(n+1) = ∑_{1 ≤ n ≤ N} f(n)`. -/
lemma sum_range_succ_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, f (n + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- The `K₁` coordinate: `U_{K₁,χ}(x) = √x S_χ(1/x)`. -/
lemma kernelSum_K1 (χ : ℕ → ℤ) (x : ℝ) (hx : 0 < x) :
    kernelSum A1 W1 0 ⟨0, by decide⟩ χ x = ((Real.sqrt x * sharpSum χ (1 / x) : ℝ) : ℂ) := by
  set N : ℕ := ⌊1 / x⌋₊ with hN
  have hterm : ∀ n : ℕ, A1.lam 0 (n + 1) * (χ (n + 1) : ℂ) / Real.sqrt (n + 1 : ℝ) *
      (W1.K 0 ⟨0, by decide⟩ ((n + 1 : ℝ) * x) : ℂ) =
      ((if n < N then (χ (n + 1) : ℝ) * Real.sqrt x else 0 : ℝ) : ℂ) := by
    intro (n : ℕ)
    have hK : W1.K 0 ⟨0, by decide⟩ = K1 := rfl
    have hlam : A1.lam 0 (n + 1) = 1 := rfl
    rw [hK, hlam, one_mul]
    have hpos : (0 : ℝ) < (n + 1 : ℝ) * x := by positivity
    have hs : Real.sqrt (n + 1 : ℝ) ≠ 0 := by positivity
    by_cases hn : n < N
    · have hle : (n + 1 : ℝ) * x ≤ 1 := by
        have h1 : n + 1 ≤ N := hn
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ 1 / x := (Nat.le_floor_iff (by positivity)).1 h1
        push_cast at h2
        rwa [le_div_iff₀ hx] at h2
      have hreal : (χ (n + 1) : ℝ) / Real.sqrt (n + 1 : ℝ) * K1 ((n + 1 : ℝ) * x) =
          (χ (n + 1) : ℝ) * Real.sqrt x := by
        rw [K1_eq hpos hle, Real.sqrt_mul (by positivity)]
        field_simp
      rw [ite_eq_left hn, ← hreal]
      push_cast
      ring
    · have hgt : 1 < (n + 1 : ℝ) * x := by
        have h1 : N < n + 1 := by omega
        have h2 : 1 / x < ((n + 1 : ℕ) : ℝ) :=
          calc 1 / x < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / x)
            _ ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h2
        rwa [div_lt_iff₀ hx] at h2
      rw [ite_eq_right hn, K1_eq_zero hgt]
      simp
  unfold kernelSum
  rw [tsum_congr hterm, tsum_eq_sum (s := Finset.range N)
      (fun (b : ℕ) (hb : b ∉ Finset.range N) => by
        rw [Finset.mem_range] at hb
        rw [ite_eq_right hb, Complex.ofReal_zero]), ← Complex.ofReal_sum]
  congr 1
  rw [Finset.sum_congr rfl
      (fun (n : ℕ) (hn : n ∈ Finset.range N) => ite_eq_left (Finset.mem_range.1 hn)),
    ← Finset.sum_mul, sum_range_succ_eq_sum_Icc (fun (n : ℕ) => (χ n : ℝ)) N, mul_comm]
  rfl

/-- The `K₂` coordinate: `U_{K₂,χ}(x) = √x A_χ(1/x)`. -/
lemma kernelSum_K2 (χ : ℕ → ℤ) (x : ℝ) (hx : 0 < x) :
    kernelSum A1 W1 0 ⟨1, by decide⟩ χ x = ((Real.sqrt x * smoothSum χ (1 / x) : ℝ) : ℂ) := by
  have hterm : ∀ n : ℕ, A1.lam 0 (n + 1) * (χ (n + 1) : ℂ) / Real.sqrt (n + 1 : ℝ) *
      (W1.K 0 ⟨1, by decide⟩ ((n + 1 : ℝ) * x) : ℂ) =
      ((Real.sqrt x * ((χ (n + 1) : ℝ) * Real.exp (-((n + 1 : ℝ) / (1 / x)))) : ℝ) : ℂ) := by
    intro (n : ℕ)
    have hK : W1.K 0 ⟨1, by decide⟩ = K2 := rfl
    have hlam : A1.lam 0 (n + 1) = 1 := rfl
    rw [hK, hlam, one_mul]
    have hs : Real.sqrt (n + 1 : ℝ) ≠ 0 := by positivity
    have hreal : (χ (n + 1) : ℝ) / Real.sqrt (n + 1 : ℝ) * K2 ((n + 1 : ℝ) * x) =
        Real.sqrt x * ((χ (n + 1) : ℝ) * Real.exp (-((n + 1 : ℝ) / (1 / x)))) := by
      have hdiv : (n + 1 : ℝ) / (1 / x) = (n + 1 : ℝ) * x := by
        rw [div_div_eq_mul_div, div_one]
      rw [K2, hdiv, Real.sqrt_mul (by positivity)]
      field_simp
    rw [← hreal]
    push_cast
    ring
  unfold kernelSum smoothSum
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, tsum_mul_left]

/-- **Round 5b, block M2.** The coordinates of §3.3. -/
theorem sharpSmoothCoords_aux : SharpSmoothCoords := by
  intro (χ : ℕ → ℤ) (u : (j : Fin 1) → Fin (W1.r j) → ℂ) (x : ℝ) (hx : 0 < x)
  unfold dirComb
  rw [Fin.sum_univ_one]
  have h2 : (∑ l : Fin (W1.r 0), (u 0 l * kernelSum A1 W1 0 l χ x).re) =
      (u 0 ⟨0, by decide⟩ * kernelSum A1 W1 0 ⟨0, by decide⟩ χ x).re +
        (u 0 ⟨1, by decide⟩ * kernelSum A1 W1 0 ⟨1, by decide⟩ χ x).re :=
    Fin.sum_univ_two (fun (l : Fin 2) => (u 0 l * kernelSum A1 W1 0 l χ x).re)
  rw [h2, kernelSum_K1 χ x hx, kernelSum_K2 χ x hx]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-! ### Directions from pairs `(u, v)` -/

/-- The direction with coordinates `(u, v)`. -/
def dirOf (uv : ℝ × ℝ) : (j : Fin 1) → Fin (W1.r j) → ℂ :=
  fun (_ : Fin 1) (l : Fin (W1.r _)) => if (l : ℕ) = 0 then (uv.1 : ℂ) else (uv.2 : ℂ)

lemma dirOf_mem (uv : ℝ × ℝ) : dirOf uv ∈ directions A1 W1 := by
  intro (j : Fin 1) (_ : A1.isReal j) (l : Fin (W1.r j))
  unfold dirOf
  split_ifs <;> simp

lemma dirOf_ne {uv : ℝ × ℝ} (huv : uv ≠ 0) : dirOf uv ≠ 0 := by
  intro (h : dirOf uv = 0)
  apply huv
  have h0 : dirOf uv 0 ⟨0, by decide⟩ = 0 := congrFun (congrFun h 0) ⟨0, by decide⟩
  have h1 : dirOf uv 0 ⟨1, by decide⟩ = 0 := congrFun (congrFun h 0) ⟨1, by decide⟩
  simp only [dirOf] at h0 h1
  norm_num at h0 h1
  exact Prod.ext h0 h1

/-! ### Sign changes under `x = 1/y` -/

/-- Functions that agree on `I` have the same count on `I`. -/
lemma signChanges_eqOn {h f : ℝ → ℝ} {I : Set ℝ} (H : ∀ x ∈ I, h x = f x) :
    signChanges h I = signChanges f I := by
  refine signChanges_congr fun (r : ℕ) => ?_
  constructor
  · rintro ⟨(l : List ℝ), (hl : l.length = r + 1), (hI : ∀ x ∈ l, x ∈ I),
      (hc : l.IsChain (Step h))⟩
    refine ⟨l, hl, hI, hc.imp_of_mem_imp
      fun (a b : ℝ) (ha : a ∈ l) (hb : b ∈ l) (hab : Step h a b) => ?_⟩
    exact ⟨hab.1, by rw [← H a (hI a ha), ← H b (hI b hb)]; exact hab.2⟩
  · rintro ⟨(l : List ℝ), (hl : l.length = r + 1), (hI : ∀ x ∈ l, x ∈ I),
      (hc : l.IsChain (Step f))⟩
    refine ⟨l, hl, hI, hc.imp_of_mem_imp
      fun (a b : ℝ) (ha : a ∈ l) (hb : b ∈ l) (hab : Step f a b) => ?_⟩
    exact ⟨hab.1, by rw [H a (hI a ha), H b (hI b hb)]; exact hab.2⟩

lemma windowI_pos {c d t x : ℝ} (hx : x ∈ windowI c d t) : 0 < x :=
  lt_trans (exp_pos _) hx.1

lemma windowJ_pos {c d t y : ℝ} (hy : y ∈ windowJ c d t) : 0 < y :=
  lt_trans (exp_pos _) hy.1

lemma inv_mem_windowJ_iff {c d t x : ℝ} (hx : 0 < x) :
    x⁻¹ ∈ windowJ c d t ↔ x ∈ windowI c d t := by
  unfold windowI windowJ
  simp only [mem_Ioo]
  rw [lt_inv_comm₀ (exp_pos _) hx, inv_lt_comm₀ hx (exp_pos _), ← Real.exp_neg, ← Real.exp_neg]
  exact and_comm

/-- `Sc_{I_T}(u · U_χ) = Sc_{J_T}(u S_χ + v A_χ)` for the direction `dirOf (u, v)`. -/
lemma signChanges_dirOf (χ : ℕ → ℤ) (uv : ℝ × ℝ) (c d t : ℝ) :
    signChanges (dirComb A1 W1 (dirOf uv) χ) (windowI c d t) =
      signChanges (fun (y : ℝ) => uv.1 * sharpSum χ y + uv.2 * smoothSum χ y)
        (windowJ c d t) := by
  set F : ℝ → ℝ := fun (y : ℝ) => uv.1 * sharpSum χ y + uv.2 * smoothSum χ y with hF
  have h1 : signChanges (dirComb A1 W1 (dirOf uv) χ) (windowI c d t) =
      signChanges (fun (x : ℝ) => Real.sqrt x * (F ∘ fun (z : ℝ) => z⁻¹) x) (windowI c d t) := by
    refine signChanges_eqOn fun (x : ℝ) (hx : x ∈ windowI c d t) => ?_
    rw [sharpSmoothCoords_aux χ _ x (windowI_pos hx)]
    simp [dirOf, hF, one_div]
  have hanti : StrictAntiOn (fun (z : ℝ) => z⁻¹) (windowI c d t) :=
    (strictAntiOn_inv_pos (G₀ := ℝ)).mono fun (x : ℝ) (hx : x ∈ windowI c d t) =>
      (windowI_pos hx : 0 < x)
  have hmaps : MapsTo (fun (z : ℝ) => z⁻¹) (windowI c d t) (windowJ c d t) :=
    fun (x : ℝ) (hx : x ∈ windowI c d t) => (inv_mem_windowJ_iff (windowI_pos hx)).2 hx
  have hsurj : SurjOn (fun (z : ℝ) => z⁻¹) (windowI c d t) (windowJ c d t) := by
    intro (y : ℝ) (hy : y ∈ windowJ c d t)
    have hy0 : 0 < y := windowJ_pos hy
    refine ⟨y⁻¹, ?_, inv_inv y⟩
    rw [← inv_mem_windowJ_iff (inv_pos.2 hy0), inv_inv]
    exact hy
  rw [h1, signChanges_mul_pos fun (x : ℝ) (hx : x ∈ windowI c d t) =>
      Real.sqrt_pos.2 (windowI_pos hx),
    signChanges_comp_of_strictAntiOn hanti hmaps hsurj]

/-- The infimum over directions bounds the infimum over pairs `(u, v) ≠ 0`. -/
lemma iInf_directions_le (χ : ℕ → ℤ) (c d t : ℝ) :
    (⨅ (u : (j : Fin 1) → Fin (W1.r j) → ℂ) (_ : u ∈ directions A1 W1 ∧ u ≠ 0),
        signChanges (dirComb A1 W1 u χ) (windowI c d t)) ≤
      ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
        signChanges (fun (y : ℝ) => uv.1 * sharpSum χ y + uv.2 * smoothSum χ y)
          (windowJ c d t) :=
  le_iInf₂ fun (uv : ℝ × ℝ) (huv : uv ≠ 0) =>
    (iInf₂_le (dirOf uv) ⟨dirOf_mem uv, dirOf_ne huv⟩).trans_eq (signChanges_dirOf χ uv c d t)

/-! ### Convergence in probability is monotone -/

/-- A smaller event has a smaller proportion. -/
lemma proportion_mono (S : Finset ℤ) {p q : ℤ → Prop} (h : ∀ s ∈ S, p s → q s) :
    proportion S p ≤ proportion S q := by
  unfold proportion
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.2 (Finset.card_le_card (Finset.monotone_filter_right S h))) (Nat.cast_nonneg _)

/-- If `Z ≤ Z'` eventually and `Z → ∞` in probability, then `Z' → ∞` in probability. -/
lemma tendstoInProbTop_mono {S : ℝ → Finset ℤ} {Z Z' : ℝ → ℤ → ℕ∞}
    (hle : ∀ᶠ (X : ℝ) in atTop, ∀ D : ℤ, Z X D ≤ Z' X D) (hZ : TendstoInProbTop S Z) :
    TendstoInProbTop S Z' := by
  intro (B : ℕ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ B)
    (Eventually.of_forall fun (X : ℝ) => ?_) ?_
  · unfold proportion
    positivity
  · filter_upwards [hle] with (X : ℝ) (hX : ∀ D : ℤ, Z X D ≤ Z' X D)
    exact proportion_mono (S X) fun (D : ℤ) (_ : D ∈ S X) (hD : Z' X D ≤ (B : ℕ∞)) =>
      (hX D).trans hD

/-! ### Integer parts -/

lemma sharpSum_floor (χ : ℕ → ℤ) (y : ℝ) : sharpSum χ y = sharpSum χ (⌊y⌋₊ : ℝ) := by
  unfold sharpSum
  rw [Nat.floor_natCast]

/-- `e^{c' t} - 1 ≥ e^{c t}` once `(c' - c) t ≥ 1`. -/
lemma exp_add_one_le {c c' t : ℝ} (hc : 0 < c) (hcc' : c < c') (ht : 1 / (c' - c) ≤ t) :
    exp (c * t) + 1 ≤ exp (c' * t) := by
  have hpos : 0 < c' - c := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 1 ≤ (c' - c) * t := by
    rw [div_le_iff₀ hpos] at ht
    linarith
  have h2 : 2 ≤ exp ((c' - c) * t) := by
    have := Real.add_one_le_exp ((c' - c) * t)
    linarith
  have h3 : 1 ≤ exp (c * t) := Real.one_le_exp (by positivity)
  have h4 : exp (c' * t) = exp (c * t) * exp ((c' - c) * t) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h4]
  nlinarith

/-- For large `t`, integer parts of points of `J'_t` lie in `J_t`. -/
lemma floor_mem_windowJ {c c' d' d t y : ℝ} (hc : 0 < c) (hcc' : c < c') (hd' : d' < d)
    (ht : 1 / (c' - c) ≤ t) (hy : y ∈ windowJ c' d' t) : (⌊y⌋₊ : ℝ) ∈ windowJ c d t := by
  have hpos : 0 < c' - c := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hy0 : 0 < y := windowJ_pos hy
  obtain ⟨(hy1 : exp (c' * t) < y), (hy2 : y < exp (d' * t))⟩ := hy
  constructor
  · have h1 := exp_add_one_le hc hcc' ht
    have h2 := Nat.lt_floor_add_one y
    linarith
  · have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0.le
    have h2 : exp (d' * t) ≤ exp (d * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hd'.le ht0.le)
    linarith

end Theorem12

open Theorem12

/-- **Round 5b, block M2.** The coordinates of §3.3: for `λ = 1`, `K₁ = √t 1_{(0,1]}` and
`K₂ = √t e^{-t}`, `u · U_χ(x) = √x (Re u₁ S_χ(1/x) + Re u₂ A_χ(1/x))` for `x > 0`. -/
theorem sharpSmoothCoords : SharpSmoothCoords := sharpSmoothCoords_aux

/-- **Theorem 1.2 from Theorem 2.1** (§3.3). -/
theorem theorem_1_2 (h21 : Theorem_2_1) : Theorem_1_2 := by
  intro (s : Sample) (T : ℝ → ℝ) (hT : Admissible T) (c : ℝ) (d : ℝ) (hc : 0 < c) (hcd : c < d)
  have H : ∀ c' d' : ℝ, 0 < c' → c' < d' →
      TendstoInProbTop s.points (fun (X : ℝ) (D : ℤ) =>
        ⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
          signChanges (fun (y : ℝ) => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
            (windowJ c' d' (T X))) := by
    intro (c' : ℝ) (d' : ℝ) (hc' : 0 < c') (hcd' : c' < d')
    have h := (h21 1 SharpSmooth.A1 SharpSmooth.W1 SharpSmooth.hyp.1 SharpSmooth.hyp.2 s).1
      T hT c' d' hc' hcd'
    exact tendstoInProbTop_mono (Eventually.of_forall fun (X : ℝ) (D : ℤ) =>
      iInf_directions_le (s.char D) c' d' (T X)) h
  refine ⟨H c d hc hcd, ?_⟩
  set c' : ℝ := c + (d - c) / 3 with hc'def
  set d' : ℝ := d - (d - c) / 3 with hd'def
  have hcc' : c < c' := by rw [hc'def]; linarith
  have hd'd : d' < d := by rw [hd'def]; linarith
  have hcd' : c' < d' := by rw [hc'def, hd'def]; linarith
  refine tendstoInProbTop_mono ?_ (H c' d' (hc.trans hcc') hcd')
  filter_upwards [hT.1.eventually_ge_atTop (1 / (c' - c))] with (X : ℝ) (hX : 1 / (c' - c) ≤ T X)
    (D : ℤ)
  have h10 : ((1 : ℝ), (0 : ℝ)) ≠ 0 := by simp
  calc (⨅ (uv : ℝ × ℝ) (_ : uv ≠ 0),
          signChanges (fun (y : ℝ) => uv.1 * sharpSum (s.char D) y + uv.2 * smoothSum (s.char D) y)
            (windowJ c' d' (T X)))
      ≤ signChanges (fun (y : ℝ) => ((1 : ℝ), (0 : ℝ)).1 * sharpSum (s.char D) y +
          ((1 : ℝ), (0 : ℝ)).2 * smoothSum (s.char D) y) (windowJ c' d' (T X)) :=
        iInf₂_le ((1 : ℝ), (0 : ℝ)) h10
    _ = signChanges (sharpSum (s.char D)) (windowJ c' d' (T X)) := by
        congr 1
        funext (y : ℝ)
        simp
    _ ≤ signChanges (sharpSum (s.char D)) (windowJ c d (T X) ∩ range ((↑) : ℕ → ℝ)) :=
        signChanges_le_signChanges_natCast
          (fun (y : ℝ) (_ : y ∈ windowJ c' d' (T X)) => sharpSum_floor (s.char D) y)
          (fun (y : ℝ) (hy : y ∈ windowJ c' d' (T X)) => floor_mem_windowJ hc hcc' hd'd hX hy)

end

end LocalSigns

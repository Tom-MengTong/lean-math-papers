import Mathlib

/-!
# Strict sign changes on a set of reals

This file formalizes the counting function `Sc_I(h)` of the manuscript
*Local sign changes of quadratic twists of cusp forms and character sums* (§1.1):

> For a real function `h` on an interval `I`, let `Sc_I(h)` be the supremum of the integers
> `r ≥ 0` for which there are points `x₀ < ⋯ < x_r` in `I` with `h(xᵢ)h(xᵢ₊₁) < 0` for
> `0 ≤ i < r`. We set the count to zero if there is no change of sign.

The points are encoded as a list `[x₀, …, x_r]`. The value lies in `ℕ∞`.

The deterministic steps of the manuscript that only manipulate sign changes are proved here:

* `signChanges_mono`: monotonicity in the set;
* `signChanges_mul_pos`, `signChanges_const_mul`, `signChanges_neg`: a common positive factor
  depending on `x`, a nonzero constant factor, a sign (remark after Theorem 2.1);
* `signChanges_comp_of_strictMonoOn`, `signChanges_comp_of_strictAntiOn`: change of variables
  `x = e^{-v/a}`, `x = 1/y`, which reverses the order and preserves the count (§3.3, §7);
* `add_le_signChanges_union`: counts on two ordered sets add up (proof of (2.8) in §7);
* `signChanges_le_signChanges_natCast`: sampling a step function at integer parts (§3.3, last
  sentences of the deduction of Theorem 1.2);
* `natCast_le_signChanges_of_integrals`: integrals against nonnegative tests with alternating
  strict signs force sign changes (§7, "A strictly signed integral against a nonnegative test
  gives a value of the same strict sign in its support");
* `ENat.iInf_le_natCast_iff`: an infimum of counts is at most `B` iff some count is (used to
  read the statements `inf_u Sc(u·U) → ∞`).
-/

namespace LocalSigns

open List MeasureTheory

/-- One step of an alternating string: strictly increasing, with values of opposite strict
signs. -/
def Step (h : ℝ → ℝ) (a b : ℝ) : Prop := a < b ∧ h a * h b < 0

/-- There are `r + 1` points `x₀ < ⋯ < x_r` in `I` with `h(xᵢ)h(xᵢ₊₁) < 0`. -/
def HasAlternation (h : ℝ → ℝ) (I : Set ℝ) (r : ℕ) : Prop :=
  ∃ l : List ℝ, l.length = r + 1 ∧ (∀ x ∈ l, x ∈ I) ∧ l.IsChain (Step h)

/-- `Sc_I(h)`: the supremum of the `r` with `HasAlternation h I r`; zero if there is none. -/
noncomputable def signChanges (h : ℝ → ℝ) (I : Set ℝ) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : HasAlternation h I r), (r : ℕ∞)

variable {h g : ℝ → ℝ} {I J : Set ℝ}

lemma HasAlternation.of_le {r s : ℕ} (H : HasAlternation h I r) (hs : s ≤ r) :
    HasAlternation h I s := by
  obtain ⟨l, hl, hI, hc⟩ := H
  refine ⟨l.take (s + 1), ?_, fun x hx => hI x (List.mem_of_mem_take hx), hc.take _⟩
  simp [hl]
  omega

lemma HasAlternation.mono {r : ℕ} (H : HasAlternation h I r) (hIJ : I ⊆ J) :
    HasAlternation h J r := by
  obtain ⟨l, hl, hI, hc⟩ := H
  exact ⟨l, hl, fun x hx => hIJ (hI x hx), hc⟩

lemma natCast_le_signChanges {r : ℕ} (H : HasAlternation h I r) :
    (r : ℕ∞) ≤ signChanges h I :=
  le_iSup₂ (f := fun r (_ : HasAlternation h I r) => (r : ℕ∞)) r H

lemma hasAlternation_of_natCast_le {r : ℕ} (hr : 0 < r) (H : (r : ℕ∞) ≤ signChanges h I) :
    HasAlternation h I r := by
  have hlt : ((r - 1 : ℕ) : ℕ∞) < signChanges h I :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hr one_pos) H
  rw [signChanges, lt_iSup_iff] at hlt
  obtain ⟨s, hs⟩ := hlt
  rw [lt_iSup_iff] at hs
  obtain ⟨Hs, hrs⟩ := hs
  have : r - 1 < s := by exact_mod_cast hrs
  exact Hs.of_le (by omega)

/-- The basic characterization of `Sc`. -/
theorem natCast_le_signChanges_iff {r : ℕ} :
    (r : ℕ∞) ≤ signChanges h I ↔ r = 0 ∨ HasAlternation h I r := by
  constructor
  · intro H
    rcases Nat.eq_zero_or_pos r with hr | hr
    · exact Or.inl hr
    · exact Or.inr (hasAlternation_of_natCast_le hr H)
  · rintro (rfl | H)
    · simp
    · exact natCast_le_signChanges H

lemma signChanges_le_of_forall {f : ℝ → ℝ} {K : Set ℝ}
    (H : ∀ r, HasAlternation h I r → HasAlternation f K r) :
    signChanges h I ≤ signChanges f K :=
  iSup₂_le fun r Hr => natCast_le_signChanges (H r Hr)

lemma signChanges_congr {f : ℝ → ℝ} {K : Set ℝ}
    (H : ∀ r, HasAlternation h I r ↔ HasAlternation f K r) :
    signChanges h I = signChanges f K :=
  le_antisymm (signChanges_le_of_forall fun r => (H r).1)
    (signChanges_le_of_forall fun r => (H r).2)

theorem signChanges_mono (hIJ : I ⊆ J) : signChanges h I ≤ signChanges h J :=
  signChanges_le_of_forall fun _ H => H.mono hIJ

/-! ### Factors -/

/-- A common positive factor depending on `x` does not change the count. -/
theorem signChanges_mul_pos {w : ℝ → ℝ} (hw : ∀ x ∈ I, 0 < w x) :
    signChanges (fun x => w x * h x) I = signChanges h I := by
  refine signChanges_congr fun r => ?_
  constructor <;> rintro ⟨l, hl, hI, hc⟩ <;> refine ⟨l, hl, hI, ?_⟩ <;>
    refine hc.imp_of_mem_imp fun a b ha hb hab => ⟨hab.1, ?_⟩
  · have e : h a * h b * (w a * w b) = w a * h a * (w b * h b) := by ring
    have hpos : 0 < w a * w b := mul_pos (hw a (hI a ha)) (hw b (hI b hb))
    by_contra hcon
    replace hcon := not_lt.1 hcon
    nlinarith [hab.2, mul_nonneg hcon hpos.le]
  · have e : w a * h a * (w b * h b) = h a * h b * (w a * w b) := by ring
    rw [e]
    exact mul_neg_of_neg_of_pos hab.2 (mul_pos (hw a (hI a ha)) (hw b (hI b hb)))

/-- A nonzero constant factor does not change the count. -/
theorem signChanges_const_mul {c : ℝ} (hc : c ≠ 0) :
    signChanges (fun x => c * h x) I = signChanges h I := by
  refine signChanges_congr fun r => ?_
  have key : ∀ a b, Step (fun x => c * h x) a b ↔ Step h a b := by
    intro a b
    have e : c * h a * (c * h b) = (c * c) * (h a * h b) := by ring
    have hcc : 0 < c * c := mul_self_pos.2 hc
    simp only [Step, e]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra hcon
      replace hcon := not_lt.1 hcon
      nlinarith [mul_nonneg hcc.le hcon]
    · rintro ⟨h1, h2⟩
      exact ⟨h1, mul_neg_of_pos_of_neg hcc h2⟩
  constructor <;> rintro ⟨l, hl, hI, hc⟩ <;> refine ⟨l, hl, hI, ?_⟩
  · exact hc.imp fun a b hab => (key a b).1 hab
  · exact hc.imp fun a b hab => (key a b).2 hab

/-- Changing the sign of the function does not change the count. -/
theorem signChanges_neg : signChanges (fun x => -h x) I = signChanges h I := by
  have := signChanges_const_mul (h := h) (I := I) (c := -1) (by norm_num)
  simpa using this

/-! ### Changes of variables -/

/-- An increasing change of variables `φ : I' → I` onto `I` preserves the count. -/
theorem signChanges_comp_of_strictMonoOn {φ : ℝ → ℝ} {I' : Set ℝ} (hφ : StrictMonoOn φ I')
    (hmaps : Set.MapsTo φ I' I) (hsurj : Set.SurjOn φ I' I) :
    signChanges (h ∘ φ) I' = signChanges h I := by
  refine signChanges_congr fun r => ⟨?_, ?_⟩
  · rintro ⟨l, hl, hI, hc⟩
    refine ⟨l.map φ, by simp [hl], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hmaps (hI y hy)
    · rw [List.isChain_map]
      exact hc.imp_of_mem_imp fun a b ha hb hab => ⟨hφ (hI a ha) (hI b hb) hab.1, hab.2⟩
  · rintro ⟨l, hl, hI, hc⟩
    set ψ := Function.invFunOn φ I'
    have hψ : ∀ x ∈ I, ψ x ∈ I' ∧ φ (ψ x) = x := fun x hx =>
      ⟨Function.invFunOn_mem (hsurj hx), Function.invFunOn_eq (hsurj hx)⟩
    refine ⟨l.map ψ, by simp [hl], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (hψ y (hI y hy)).1
    · rw [List.isChain_map]
      refine hc.imp_of_mem_imp fun a b ha hb hab => ?_
      obtain ⟨ha1, ha2⟩ := hψ a (hI a ha)
      obtain ⟨hb1, hb2⟩ := hψ b (hI b hb)
      refine ⟨(hφ.lt_iff_lt ha1 hb1).1 (by rw [ha2, hb2]; exact hab.1), ?_⟩
      simp only [Function.comp, ha2, hb2]
      exact hab.2

/-- A decreasing change of variables `φ : I' → I` onto `I` preserves the count. -/
theorem signChanges_comp_of_strictAntiOn {φ : ℝ → ℝ} {I' : Set ℝ} (hφ : StrictAntiOn φ I')
    (hmaps : Set.MapsTo φ I' I) (hsurj : Set.SurjOn φ I' I) :
    signChanges (h ∘ φ) I' = signChanges h I := by
  refine signChanges_congr fun r => ⟨?_, ?_⟩
  · rintro ⟨l, hl, hI, hc⟩
    refine ⟨(l.map φ).reverse, by simp [hl], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      exact hmaps (hI y hy)
    · rw [List.isChain_reverse, List.isChain_map]
      refine hc.imp_of_mem_imp fun a b ha hb hab => ⟨hφ (hI a ha) (hI b hb) hab.1, ?_⟩
      simpa [Function.comp, mul_comm] using hab.2
  · rintro ⟨l, hl, hI, hc⟩
    set ψ := Function.invFunOn φ I'
    have hψ : ∀ x ∈ I, ψ x ∈ I' ∧ φ (ψ x) = x := fun x hx =>
      ⟨Function.invFunOn_mem (hsurj hx), Function.invFunOn_eq (hsurj hx)⟩
    refine ⟨(l.map ψ).reverse, by simp [hl], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      exact (hψ y (hI y hy)).1
    · rw [List.isChain_reverse, List.isChain_map]
      refine hc.imp_of_mem_imp fun a b ha hb hab => ?_
      obtain ⟨ha1, ha2⟩ := hψ a (hI a ha)
      obtain ⟨hb1, hb2⟩ := hψ b (hI b hb)
      refine ⟨(hφ.lt_iff_gt ha1 hb1).1 (by rw [ha2, hb2]; exact hab.1), ?_⟩
      simp only [Function.comp, ha2, hb2]
      rw [mul_comm]
      exact hab.2

/-! ### Adding counts on ordered sets -/

private lemma sign_trans {x y z : ℝ} (hxy : 0 < x * y) (hyz : y * z < 0) : x * z < 0 := by
  have e : (x * z) * (y * y) = (x * y) * (y * z) := by ring
  by_contra hcon
  replace hcon := not_lt.1 hcon
  nlinarith [mul_neg_of_pos_of_neg hxy hyz, mul_nonneg hcon (mul_self_nonneg y)]

/-- Concatenating two alternating strings on ordered sets: the counts add up. If the adjoining
signs agree, the first point of the second string is discarded; otherwise its last point. -/
theorem HasAlternation.append {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (H₁ : HasAlternation h I r)
    (H₂ : HasAlternation h J s) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x < y) :
    HasAlternation h (I ∪ J) (r + s) := by
  obtain ⟨l₁, hl₁, hI₁, hc₁⟩ := H₁
  obtain ⟨l₂, hl₂, hI₂, hc₂⟩ := H₂
  -- write `l₁ = l₀ ++ [a]` with `l₀ = l' ++ [z]` and `l₂ = b :: c :: t`
  rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₀, a, rfl⟩
  · simp at hl₁
  rcases List.eq_nil_or_concat l₀ with rfl | ⟨l', z, rfl⟩
  · simp at hl₁; omega
  simp only [List.concat_eq_append] at hl₁ hI₁ hc₁
  rcases l₂ with _ | ⟨b, _ | ⟨c, t⟩⟩
  · simp at hl₂
  · simp at hl₂; omega
  have hza : Step h z a := by
    have := (List.isChain_append.1 hc₁).2.2
    simpa using this
  have hbc : Step h b c := (List.isChain_cons_cons.1 hc₂).1
  have ha0 : h a ≠ 0 := fun h0 => by have := hza.2; rw [h0, mul_zero] at this; exact lt_irrefl _ this
  have hb0 : h b ≠ 0 := fun h0 => by have := hbc.2; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have haI : a ∈ I := hI₁ a (by simp)
  have hbJ : b ∈ J := hI₂ b (by simp)
  have hcJ : c ∈ J := hI₂ c (by simp)
  by_cases hab : h a * h b < 0
  · -- keep all of `l₁`, drop the last point of `l₂`
    refine ⟨(l' ++ [z] ++ [a]) ++ (b :: c :: t).dropLast, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_dropLast] at hl₁ hl₂ ⊢
      simp at hl₁ hl₂ ⊢
      omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (hI₁ x hx)
      · exact Or.inr (hI₂ x (List.dropLast_subset _ hx))
    · refine List.IsChain.append hc₁ ?_ ?_
      · rw [List.dropLast_eq_take]; exact hc₂.take _
      · intro x hx y hy
        simp at hx
        have : (b :: c :: t).dropLast.head? = some b := by simp
        rw [this] at hy
        simp at hy
        subst hx; subst hy
        exact ⟨hIJ _ haI _ hbJ, hab⟩
  · -- the adjoining signs agree: drop the first point `b` of `l₂`
    have hab' : 0 < h a * h b := lt_of_le_of_ne (not_lt.1 hab) (mul_ne_zero ha0 hb0).symm
    refine ⟨(l' ++ [z] ++ [a]) ++ (c :: t), ?_, ?_, ?_⟩
    · simp at hl₁ hl₂ ⊢
      omega
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (hI₁ x hx)
      · exact Or.inr (hI₂ x (List.mem_cons_of_mem _ hx))
    · refine List.IsChain.append hc₁ (List.isChain_cons_cons.1 hc₂).2 ?_
      intro x hx y hy
      simp at hx hy
      subst hx; subst hy
      exact ⟨hIJ _ haI _ hcJ, sign_trans hab' hbc.2⟩

/-- Counts on two ordered sets add up (§7, proof of (2.8)). -/
theorem add_le_signChanges_union (hIJ : ∀ x ∈ I, ∀ y ∈ J, x < y) :
    signChanges h I + signChanges h J ≤ signChanges h (I ∪ J) := by
  have hI := signChanges_mono (h := h) (Set.subset_union_left (s := I) (t := J))
  have hJ := signChanges_mono (h := h) (Set.subset_union_right (s := I) (t := J))
  induction ha : signChanges h I using ENat.recTopCoe with
  | top => rw [ha] at hI; simp [top_le_iff.1 hI]
  | coe r =>
    induction hb : signChanges h J using ENat.recTopCoe with
    | top => rw [hb] at hJ; simp [top_le_iff.1 hJ]
    | coe s =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simpa [hb] using hJ
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · simpa [ha] using hI
      have H₁ := hasAlternation_of_natCast_le hr ha.symm.le
      have H₂ := hasAlternation_of_natCast_le hs hb.symm.le
      exact_mod_cast natCast_le_signChanges (H₁.append hr hs H₂ hIJ)

/-! ### Integer sampling of a step function -/

/-- If `S` is constant on `[n, n+1)` along `I`, alternations of `S` at real points of `I` give
alternations at the integer parts, provided these lie in `J` (§3.3, deduction of Theorem 1.2). -/
theorem signChanges_le_signChanges_natCast {S : ℝ → ℝ} (hS : ∀ y ∈ I, S y = S ⌊y⌋₊)
    (hJ : ∀ y ∈ I, (⌊y⌋₊ : ℝ) ∈ J) :
    signChanges S I ≤ signChanges S (J ∩ Set.range ((↑) : ℕ → ℝ)) := by
  refine signChanges_le_of_forall fun r => ?_
  rintro ⟨l, hl, hI, hc⟩
  refine ⟨l.map fun y => (⌊y⌋₊ : ℝ), by simp [hl], ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨hJ y (hI y hy), ⌊y⌋₊, rfl⟩
  · rw [List.isChain_map]
    refine hc.imp_of_mem_imp fun a b ha hb hab => ?_
    have hSa := hS a (hI a ha)
    have hSb := hS b (hI b hb)
    have hprod : S ⌊a⌋₊ * S ⌊b⌋₊ < 0 := by rw [← hSa, ← hSb]; exact hab.2
    refine ⟨?_, hprod⟩
    have hle : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab.1.le
    have hne : ⌊a⌋₊ ≠ ⌊b⌋₊ := by
      intro he
      rw [he] at hprod
      exact absurd hprod (not_lt.2 (mul_self_nonneg _))
    exact_mod_cast lt_of_le_of_ne hle hne

/-! ### From signed integrals to sign changes -/

/-- Integrals against nonnegative tests `φᵢ` supported in ordered sets `Jᵢ ⊆ I`, with
alternating strict signs `(-1)ⁱ ∫ h φᵢ > 0`, force at least `B` sign changes of `h` on `I`.
No continuity of `h` is used: a positive integral has a point where the integrand is
positive. -/
theorem natCast_le_signChanges_of_integrals {B : ℕ} (K : Fin (B + 1) → Set ℝ)
    (hKI : ∀ i, K i ⊆ I) (hord : ∀ i j : Fin (B + 1), i < j → ∀ x ∈ K i, ∀ y ∈ K j, x < y)
    (φ : Fin (B + 1) → ℝ → ℝ) (hφ0 : ∀ i x, 0 ≤ φ i x) (hφK : ∀ i x, φ i x ≠ 0 → x ∈ K i)
    (hsign : ∀ i : Fin (B + 1), 0 < (-1) ^ (i : ℕ) * ∫ x, h x * φ i x) :
    (B : ℕ∞) ≤ signChanges h I := by
  have hpt : ∀ i : Fin (B + 1), ∃ x, x ∈ K i ∧ 0 < (-1) ^ (i : ℕ) * h x := by
    intro i
    by_contra hcon
    push Not at hcon
    have hle : (fun x => (-1) ^ (i : ℕ) * (h x * φ i x)) ≤ 0 := by
      intro x
      by_cases hx : φ i x = 0
      · simp [hx]
      · have := hcon x (hφK i x hx)
        simp only [Pi.zero_apply]
        have e : (-1) ^ (i : ℕ) * (h x * φ i x) = ((-1) ^ (i : ℕ) * h x) * φ i x := by ring
        rw [e]
        exact mul_nonpos_of_nonpos_of_nonneg this (hφ0 i x)
    have := integral_nonpos (μ := volume) hle
    rw [integral_const_mul] at this
    exact absurd (hsign i) (not_lt.2 this)
  choose x hxK hxs using hpt
  refine natCast_le_signChanges ⟨List.ofFn x, by simp, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact hKI i (hxK i)
  · rw [List.isChain_ofFn]
    intro i hi
    refine ⟨hord _ _ (by simp [Fin.lt_def]) _ (hxK _) _ (hxK _), ?_⟩
    have h1 := hxs ⟨i, by omega⟩
    have h2 := hxs ⟨i + 1, hi⟩
    simp only at h1 h2
    have e : ((-1) ^ i * h (x ⟨i, by omega⟩)) * ((-1) ^ (i + 1) * h (x ⟨i + 1, hi⟩)) =
        -(h (x ⟨i, by omega⟩) * h (x ⟨i + 1, hi⟩)) := by
      rw [pow_succ]
      have : ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
      linear_combination (-(h (x ⟨i, by omega⟩) * h (x ⟨i + 1, hi⟩))) * this
    have := mul_pos h1 h2
    rw [e] at this
    linarith

end LocalSigns

/-! ### Infima of counts -/

/-- An infimum of counts is at most `B` iff one of the counts is. -/
theorem ENat.iInf_le_natCast_iff {ι : Sort*} {g : ι → ℕ∞} {B : ℕ} :
    (⨅ i, g i) ≤ B ↔ ∃ i, g i ≤ B := by
  constructor
  · intro H
    have : (⨅ i, g i) < (B : ℕ∞) + 1 :=
      lt_of_le_of_lt H (ENat.lt_add_one_iff (by simp) |>.2 le_rfl)
    obtain ⟨i, hi⟩ := iInf_lt_iff.1 this
    exact ⟨i, (ENat.lt_add_one_iff (by simp)).1 hi⟩
  · rintro ⟨i, hi⟩
    exact iInf_le_of_le i hi

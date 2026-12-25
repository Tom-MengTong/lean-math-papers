import LocalSigns.Interfaces5a

set_option autoImplicit false

/-!
# Round 5a, block K: the Fekete identity, periodicity of the characters, odd roots

Targets of `Interfaces5a.lean`, block K, used for Corollary 1.3.

* `feketeIdentity : FeketeIdentity`. With `t = e^{-1/y} ∈ (0, 1)` and
  `f(n) = χ(n+1) t^{n+1}`, summable since a periodic `χ` is bounded
  (`Fekete.abs_le_of_periodic`), one has `f(n + q) = t^q f(n)`, so
  `∑ f = ∑_{n<q} f(n) + t^q ∑ f`. Since `χ(q) = 0`, `∑_{n<q} f(n) = F_χ(t)`; and
  `t^q = e^{-q/y}`.
* `charPeriodic : CharPeriodic`, with `X₀ = 0` (no largeness is needed).
  - Prime sample: `((n + P)/P) = (n/P)` (`jacobiSym.mod_left'`) and `(P/P) = 0`.
  - `D ≡ 1 mod 4`: `D = b*` with `b = |D|` odd, so `(D/n) = (n/b)` for `n ≥ 1`
    (`Fekete.kronecker_signed`, the proof of `kronecker_primeDisc` for odd `b`); this has
    period `b`, and vanishes at `b > 1` (`|D| ≠ 1` as `D ≠ 1` and `-1 ≢ 1 mod 4`). At `n = 0`
    both sides vanish.
  - `D = 4m`: `(D/n) = 0` at even `n` and `(D/n) = (4/n)(m/n) = (m/n)` at odd `n`, with
    period `4|m| = |D|` (`jacobiSym.mod_right`).
* `oddRootsFromChanges : OddRootsFromChanges`. `Fekete.exists_odd_root`: between two points of
  opposite strict signs there is a root of odd multiplicity (induction on the degree, writing
  `F = (X - r)^m G` at a root `r` from the intermediate value theorem). An alternating list
  `x₀ < ⋯ < x_B` in `I` gives such roots `r_i ∈ (x_i, x_{i+1})`, strictly increasing in `i`,
  and in `I` by order-connectedness.
-/

namespace LocalSigns

namespace Fekete

open Polynomial

/-- A sequence of period `q` is determined by its residues modulo `q`. -/
lemma eq_mod_of_periodic (χ : ℕ → ℤ) (q : ℕ) (hper : ∀ n : ℕ, χ (n + q) = χ n) (n : ℕ) :
    χ n = χ (n % q) := by
  have key : ∀ (k r : ℕ), χ (r + q * k) = χ r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih => intro r; rw [mul_add, mul_one, ← add_assoc, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div n q]
  exact key _ _

/-- A periodic sequence is bounded. -/
lemma abs_le_of_periodic (χ : ℕ → ℤ) (q : ℕ) (hq : 0 < q) (hper : ∀ n : ℕ, χ (n + q) = χ n)
    (n : ℕ) : |(χ n : ℝ)| ≤ ∑ r ∈ Finset.range q, |(χ r : ℝ)| := by
  rw [eq_mod_of_periodic χ q hper n]
  exact Finset.single_le_sum (f := fun r : ℕ => |(χ r : ℝ)|) (fun (r : ℕ) _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.mod_lt n hq))

end Fekete

open Fekete in
theorem feketeIdentity : FeketeIdentity := by
  intro χ q hq hper hq0 y hy
  set t : ℝ := Real.exp (-(1 / y)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (one_div_pos.2 hy))
  have hpow : ∀ n : ℕ, Real.exp (-((n : ℝ) / y)) = t ^ n := by
    intro n
    rw [ht, ← Real.exp_nat_mul]
    congr 1
    ring
  set f : ℕ → ℝ := fun n : ℕ => (χ (n + 1) : ℝ) * t ^ (n + 1) with hf
  have hsmooth : smoothSum χ y = ∑' n : ℕ, f n := by
    unfold smoothSum
    congr 1
    ext n
    have := hpow (n + 1)
    push_cast at this
    rw [this]
  set M : ℝ := ∑ r ∈ Finset.range q, |(χ r : ℝ)| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun (r : ℕ) _ => abs_nonneg _
  have hsum : Summable f := by
    refine (summable_geometric_of_lt_one ht0.le ht1).mul_left (M * t) |>.of_norm_bounded ?_
    intro n
    rw [hf, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht0]
    calc |(χ (n + 1) : ℝ)| * t ^ (n + 1) ≤ M * t ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (abs_le_of_periodic χ q hq hper (n + 1)) (by positivity)
      _ = M * t * t ^ n := by ring
  have hshift : ∀ i : ℕ, f (i + q) = t ^ q * f i := by
    intro i
    rw [hf]
    dsimp only
    rw [show i + q + 1 = i + 1 + q by ring, hper]
    ring
  have hsplit := hsum.sum_add_tsum_nat_add q
  simp only [hshift] at hsplit
  rw [tsum_mul_left] at hsplit
  have hA : ∑ i ∈ Finset.range q, f i = (fekete χ q).eval t := by
    obtain ⟨q', rfl⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Finset.sum_range_succ, fekete, Polynomial.eval_finsetSum, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel]
    have hlast : f q' = 0 := by rw [hf]; dsimp only; rw [hq0]; simp
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun (k : ℕ) _ => ?_
    rw [hf]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [add_comm 1 k]
  have htq : t ^ q < 1 := pow_lt_one₀ ht0.le ht1 hq.ne'
  rw [hpow q, hsmooth, ← hA, eq_div_iff (sub_pos.2 htq).ne']
  linarith

namespace Fekete

lemma kronecker_eq_chi8 (D : ℤ) {n : ℕ} (hn : n ≠ 0) :
    kronecker D n = ZMod.χ₈ (D : ZMod 8) ^ n.factorization 2 *
      jacobiSym D (n / 2 ^ n.factorization 2) := by
  unfold kronecker
  rw [ite_eq_right hn]
  congr 2
  split_ifs with h
  · rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_left (by rcases h with ⟨t, rfl⟩; omega)]
  · rfl

lemma kronecker_odd {n : ℕ} (hn : ¬ 2 ∣ n) (D : ℤ) : kronecker D n = jacobiSym D n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero 2)
  rw [kronecker_eq_chi8 _ hn0, Nat.factorization_eq_zero_of_not_dvd hn]
  simp

lemma kronecker_of_even {D : ℤ} (hD : Even D) {n : ℕ} (hn : 2 ∣ n) : kronecker D n = 0 := by
  unfold kronecker
  split_ifs with h0
  · rfl
  · rw [zero_pow (Nat.Prime.factorization_pos_of_dvd Nat.prime_two h0 hn).ne', zero_mul]

/-- `(b*/n) = (n/b)` for odd `b ≥ 1` and `n ≥ 1`, where `b* = ±b ≡ 1 mod 4`. This is the proof of
`kronecker_primeDisc` (`Sampling.lean`), which only uses that `P` is odd. -/
lemma kronecker_signed {b : ℕ} (hbodd : Odd b) {n : ℕ} (hn : 1 ≤ n) :
    kronecker (if (b : ℤ) % 4 = 1 then (b : ℤ) else -(b : ℤ)) n = jacobiSym (n : ℤ) b := by
  have hn0 : n ≠ 0 := by omega
  have hn_eq : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_odd : Odd (n / 2 ^ n.factorization 2) := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hP4 : b % 4 = 1 ∨ b % 4 = 3 := by
    rcases hbodd with ⟨t, rfl⟩; omega
  have hPs_odd : ¬ Even (if (b : ℤ) % 4 = 1 then (b : ℤ) else -(b : ℤ)) := by
    rcases hbodd with ⟨t, rfl⟩
    split_ifs <;> rw [Int.not_even_iff_odd] <;> [exact ⟨t, by push_cast; ring⟩;
      exact ⟨-t - 1, by push_cast; ring⟩]
  have hχ : ZMod.χ₈ (((if (b : ℤ) % 4 = 1 then (b : ℤ) else -(b : ℤ)) : ℤ) : ZMod 8) =
      ZMod.χ₈ (b : ZMod 8) := by
    rw [← Int.cast_natCast (R := ZMod 8), ZMod.χ₈_int_eq_if_mod_eight,
      ZMod.χ₈_int_eq_if_mod_eight]
    have : (b : ℤ) % 2 = 1 := by rcases hbodd with ⟨t, rfl⟩; push_cast; omega
    split_ifs <;> omega
  unfold kronecker
  rw [ite_eq_right hn0, ite_eq_right hPs_odd, hχ]
  generalize n / 2 ^ n.factorization 2 = m at hn_eq hm_odd ⊢
  generalize n.factorization 2 = k at hn_eq ⊢
  have hJ : jacobiSym (if (b : ℤ) % 4 = 1 then (b : ℤ) else -(b : ℤ)) m =
      jacobiSym (m : ℤ) b := by
    rcases hP4 with h | h
    · rw [ite_eq_left (by omega)]
      exact jacobiSym.quadratic_reciprocity_one_mod_four h hm_odd
    · rw [ite_eq_right (by omega), show -(b : ℤ) = -1 * b by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_eq_if_mod_four]
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rcases hm_odd with ⟨t, rfl⟩; omega
      rcases hm4 with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_left h', one_mul]
        exact (jacobiSym.quadratic_reciprocity_one_mod_four h' hbodd).symm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          jacobiSym.quadratic_reciprocity_three_mod_four h h']
        ring
  rw [hJ, ← hn_eq]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hbodd]

/-- `(b/b) = 0` for `b > 1`. -/
lemma jacobiSym_self {b : ℕ} (hb : 1 < b) : jacobiSym (b : ℤ) b = 0 := by
  have : NeZero b := ⟨by omega⟩
  rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast, Nat.gcd_self]
  omega

lemma jacobiSym_add_self (n b : ℕ) : jacobiSym ((n + b : ℕ) : ℤ) b = jacobiSym (n : ℤ) b :=
  jacobiSym.mod_left' (by push_cast; exact Int.add_emod_right _ _)

/-- Periodicity and vanishing for a fundamental discriminant. -/
lemma kronecker_periodic {D : ℤ} (hD : IsFundamentalDiscriminant D) :
    (∀ n : ℕ, kronecker D (n + D.natAbs) = kronecker D n) ∧ kronecker D D.natAbs = 0 := by
  obtain ⟨hD1, ⟨hD4, -⟩ | ⟨m, rfl, hm4, -⟩⟩ := hD
  · -- `D ≡ 1 mod 4`
    set b : ℕ := D.natAbs with hb
    have hbodd : Odd b := by
      rw [Nat.odd_iff]; omega
    have hb1 : 1 < b := by omega
    have hDb : D = if (b : ℤ) % 4 = 1 then (b : ℤ) else -(b : ℤ) := by
      split_ifs with h <;> omega
    have key : ∀ k : ℕ, 1 ≤ k → kronecker D k = jacobiSym (k : ℤ) b := by
      intro k hk
      rw [hDb]
      exact kronecker_signed hbodd hk
    refine ⟨fun n : ℕ => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_add, key b hb1.le, jacobiSym_self hb1]
        simp [kronecker]
      · rw [key _ (by omega), key n hn, jacobiSym_add_self]
    · rw [key b hb1.le, jacobiSym_self hb1]
  · -- `D = 4m`
    have hEven : Even (4 * m) := ⟨2 * m, by ring⟩
    have hb : (4 * m).natAbs = 4 * m.natAbs := by rw [Int.natAbs_mul]; rfl
    rw [hb]
    have hodd : ∀ k : ℕ, ¬ 2 ∣ k → kronecker (4 * m) k = jacobiSym m k := by
      intro k hk
      rw [kronecker_odd hk, jacobiSym.mul_left, show (4 : ℤ) = 2 ^ 2 by norm_num,
        jacobiSym.sq_one', one_mul]
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.gcd_natCast_natCast]
      exact Nat.coprime_two_left.2 (Nat.odd_iff.2 (by omega))
    refine ⟨fun n : ℕ => ?_, kronecker_of_even hEven (by omega)⟩
    by_cases hn : 2 ∣ n
    · rw [kronecker_of_even hEven hn, kronecker_of_even hEven (by omega)]
    · have hn' : ¬ 2 ∣ n + 4 * m.natAbs := by omega
      rw [hodd _ hn, hodd _ hn', jacobiSym.mod_right m (Nat.odd_iff.2 (by omega)),
        jacobiSym.mod_right m (b := n) (Nat.odd_iff.2 (by omega)), Nat.add_mod_right]

end Fekete

open Fekete in
theorem charPeriodic : CharPeriodic := by
  intro s
  refine ⟨0, fun (X : ℝ) _ (D : ℤ) hD => ?_⟩
  cases s with
  | prime M a hM ha =>
    simp only [Sample.points, Finset.mem_filter] at hD
    obtain ⟨-, hDp, -⟩ := hD
    simp only [Sample.char, Sample.conductor]
    exact ⟨fun n : ℕ => jacobiSym_add_self n D.toNat, jacobiSym_self hDp.one_lt⟩
  | disc σ =>
    simp only [Sample.points, Finset.mem_filter] at hD
    simp only [Sample.char, Sample.conductor]
    exact kronecker_periodic hD.2.1

namespace Fekete

open Polynomial

/-- Between two points where a real polynomial has opposite strict signs, it has a root of odd
multiplicity. By induction on the degree: take a root `r` in between (intermediate value
theorem) and write `F = (X - r)^m G` with `G(r) ≠ 0`; if `m` is even then `G` has opposite signs
at the two points, and its roots of odd multiplicity are roots of `F` of the same multiplicity. -/
lemma exists_odd_root (F : ℝ[X]) {x y : ℝ} (hxy : x < y) (hs : F.eval x * F.eval y < 0) :
    ∃ r ∈ Set.Ioo x y, F.IsRoot r ∧ Odd (F.rootMultiplicity r) := by
  induction hd : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ d ih =>
  have hF : F ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨r, hr, hFr⟩ : ∃ r ∈ Set.Ioo x y, F.eval r = 0 := by
    have hc : ContinuousOn (fun t : ℝ => F.eval t) (Set.Icc x y) := F.continuous.continuousOn
    rcases mul_neg_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact intermediate_value_Ioo' hxy.le hc ⟨h2, h1⟩
    · exact intermediate_value_Ioo hxy.le hc ⟨h1, h2⟩
  have hFr' : F.IsRoot r := hFr
  obtain ⟨G, hFG, hG⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF r
  set m : ℕ := F.rootMultiplicity r with hm
  by_cases hmo : Odd m
  · exact ⟨r, hr, hFr', hmo⟩
  have hme : Even m := Nat.not_odd_iff_even.1 hmo
  have hm1 : 0 < m := (rootMultiplicity_pos hF).2 hFr'
  have hG0 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hFG; exact hF hFG
  have hGr : ¬ G.IsRoot r := fun h : G.IsRoot r => hG (dvd_iff_isRoot.2 h)
  have hev : ∀ t : ℝ, F.eval t = (t - r) ^ m * G.eval t := by
    intro t
    conv_lhs => rw [hFG]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hdeg : G.natDegree < d := by
    rw [← hd, hFG, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero r)) hG0, natDegree_pow,
      natDegree_X_sub_C]
    omega
  have hGs : G.eval x * G.eval y < 0 := by
    have hpos : 0 < ((x - r) * (y - r)) ^ m :=
      hme.pow_pos (mul_ne_zero (sub_ne_zero.2 hr.1.ne) (sub_ne_zero.2 hr.2.ne'))
    have e : F.eval x * F.eval y = ((x - r) * (y - r)) ^ m * (G.eval x * G.eval y) := by
      rw [hev, hev, mul_pow]; ring
    rw [e] at hs
    exact lt_of_mul_lt_mul_left (by rw [mul_zero]; exact hs) hpos.le
  obtain ⟨s, hs', hGs', hodd⟩ := ih G.natDegree hdeg G hGs rfl
  have hsr : s ≠ r := by rintro rfl; exact hGr hGs'
  refine ⟨s, hs', ?_, ?_⟩
  · show F.eval s = 0
    rw [hev, hGs'.eq_zero, mul_zero]
  · have hmul : (X - C r) ^ m * G ≠ 0 := by rw [← hFG]; exact hF
    rw [hFG, rootMultiplicity_mul hmul, rootMultiplicity_eq_zero, zero_add]
    · exact hodd
    · intro h
      have : ((X - C r) ^ m).eval s = (s - r) ^ m := by simp
      rw [IsRoot.def, this] at h
      exact hsr (sub_eq_zero.1 (pow_eq_zero_iff hm1.ne' |>.1 h))

end Fekete

open Fekete Polynomial in
theorem oddRootsFromChanges : OddRootsFromChanges := by
  intro F I B hI hB
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · exact Nat.zero_le _
  obtain ⟨l, hl, hlI, hc⟩ := hasAlternation_of_natCast_le hBpos hB
  set g : ℕ → ℝ := fun i : ℕ => l.getD i 0 with hg
  have hgl : ∀ (i : ℕ) (hi : i < l.length), g i = l[i] := fun (i : ℕ) hi => by
    rw [hg]; exact List.getD_eq_getElem l 0 hi
  have hgI : ∀ i : ℕ, i < B + 1 → g i ∈ I := fun (i : ℕ) hi => by
    rw [hgl i (by omega)]; exact hlI _ (List.getElem_mem _)
  have hstep : ∀ i : ℕ, i < B → Step (fun t : ℝ => F.eval t) (g i) (g (i + 1)) := by
    intro i hi
    rw [hgl i (by omega), hgl (i + 1) (by omega)]
    exact List.isChain_iff_getElem.1 hc i (by omega)
  have hlt : List.Pairwise (· < ·) l := (hc.imp fun (a b : ℝ) (h : Step _ a b) => h.1).pairwise
  have hmono : ∀ i j : ℕ, i < j → j < B + 1 → g i < g j := by
    intro i j hij hj
    rw [hgl i (by omega), hgl j (by omega)]
    exact List.pairwise_iff_getElem.1 hlt i j (by omega) (by omega) hij
  have hF : F ≠ 0 := by
    rintro rfl
    have := (hstep 0 hBpos).2
    simp at this
  have hroot : ∀ i : ℕ, i < B → ∃ r : ℝ, (g i < r ∧ r < g (i + 1)) ∧ F.IsRoot r ∧
      Odd (F.rootMultiplicity r) := by
    intro i hi
    obtain ⟨r, hr, h1, h2⟩ := exists_odd_root F (hstep i hi).1 (hstep i hi).2
    exact ⟨r, hr, h1, h2⟩
  choose! r hr using hroot
  have hsm : StrictMonoOn r ↑(Finset.range B) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    calc r i < g (i + 1) := (hr i hi).1.2
      _ ≤ g j := by
        rcases Nat.lt_or_ge (i + 1) j with h | h
        · exact (hmono _ _ h (by omega)).le
        · rw [show j = i + 1 by omega]
      _ < r j := (hr j hj).1.1
  unfold signChangingZeros
  calc B = (Finset.range B).card := (Finset.card_range B).symm
    _ ≤ _ := by
      refine Finset.card_le_card_of_injOn r (fun (i : ℕ) hi => ?_) hsm.injOn
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      simp only [Finset.coe_filter, Multiset.mem_toFinset]
      refine ⟨(mem_roots hF).2 (hr i hi).2.1, ?_, (hr i hi).2.2⟩
      exact hI.out (hgI i (by omega)) (hgI (i + 1) (by omega))
        ⟨(hr i hi).1.1.le, (hr i hi).1.2.le⟩

end LocalSigns

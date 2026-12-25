import LocalSigns.Interfaces

/-!
# §4.1: the two auxiliary measures (Lemma 4.1)

Proofs of `Kronecker_primeDisc` and `Lemma_4_1` from `Interfaces.lean`.

* `kronecker_primeDisc`: `(P*/n) = (n/P)` for odd primes `P`, by quadratic reciprocity for the
  Jacobi symbol and `(2/P) = χ₈(P) = χ₈(P*)`.
* Mean zero over a period: for nonsquare `n` there is `a` coprime to `8n` with `(a/n) = -1`
  (`exists_kronecker_eq_neg_one`), so `D ↦ (D/n)` sums to zero over any `8n` consecutive integers
  (`sum_range_kronecker_eq_zero`) and its sums over intervals, also over the multiples of a fixed
  `m` in an interval, are at most `8n` in absolute value.
* `lemma_4_1_disc`: the uniform measure on `auxRange X`; domination uses the lower bound
  `≥ (B - A)/8 - √R - 1` for squarefree integers `≡ 1 mod 4` in `(A, B]`
  (`card_squarefree_Ioc_ge`, by excluding the classes `q² mod 2q²`, `q` odd).
* `lemma_4_1_prime`: the Selberg weight `W(D) = (∑_{b ∣ D, b ≤ Z} ℓ_b)²` of the manuscript,
  `Z = ⌊X^{1/40}⌋`, normalised on `auxRange X`. The main term is diagonalised exactly
  (`diag`, `selQ_eq`: `∑ ℓ_b ℓ_c/[b,c] = 1/G`); on `p ∣ D` the combined coefficients
  `ℓ_b + ℓ_{pb}` give a diagonal form with entries `0` or `y_r` (`sq_sum_selU_div_le`), hence
  main term at most `1/(pG)`. Instead of `|ℓ_b| ≤ 1` the trivial `|ℓ_b| ≤ b ≤ Z` is used, so the
  errors are `O(Z⁴) = O(X^{1/10})`. `G ≥ ½ log(Z+1)` (`log_le_two_mul_selG`) comes from
  `n = e²d`; the lower bound `#points ≥ X/(2φ(M) log X)` from the prime number theorem in
  progressions `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`.
* `lemma_4_1`: both cases.
-/

set_option autoImplicit false

namespace LocalSigns
open Finset Classical
open scoped ArithmeticFunction.Moebius Nat

theorem kronecker_primeDisc : Kronecker_primeDisc := by
  intro P hP hP2 n hn
  have hPodd : Odd P := hP.odd_of_ne_two hP2
  have hn0 : n ≠ 0 := by omega
  have hn_eq : 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n 2
  have hm_odd : Odd (n / 2 ^ n.factorization 2) := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hP4 : P % 4 = 1 ∨ P % 4 = 3 := by
    rcases hPodd with ⟨t, rfl⟩; omega
  have hPs_odd : ¬ Even (if (P : ℤ) % 4 = 1 then (P : ℤ) else -(P : ℤ)) := by
    rcases hPodd with ⟨t, rfl⟩
    split_ifs <;> rw [Int.not_even_iff_odd] <;> [exact ⟨t, by push_cast; ring⟩;
      exact ⟨-t - 1, by push_cast; ring⟩]
  have hχ : ZMod.χ₈ (((if (P : ℤ) % 4 = 1 then (P : ℤ) else -(P : ℤ)) : ℤ) : ZMod 8) =
      ZMod.χ₈ (P : ZMod 8) := by
    rw [← Int.cast_natCast (R := ZMod 8), ZMod.χ₈_int_eq_if_mod_eight,
      ZMod.χ₈_int_eq_if_mod_eight]
    have : (P : ℤ) % 2 = 1 := by rcases hPodd with ⟨t, rfl⟩; push_cast; omega
    split_ifs <;> omega
  unfold kronecker
  rw [ite_eq_right hn0, ite_eq_right hPs_odd, hχ]
  generalize n / 2 ^ n.factorization 2 = m at hn_eq hm_odd ⊢
  generalize n.factorization 2 = k at hn_eq ⊢
  have hJ : jacobiSym (if (P : ℤ) % 4 = 1 then (P : ℤ) else -(P : ℤ)) m =
      jacobiSym (m : ℤ) P := by
    rcases hP4 with h | h
    · rw [ite_eq_left (by omega)]
      exact jacobiSym.quadratic_reciprocity_one_mod_four h hm_odd
    · rw [ite_eq_right (by omega), show -(P : ℤ) = -1 * P by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hm_odd, ZMod.χ₄_nat_eq_if_mod_four]
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by rcases hm_odd with ⟨t, rfl⟩; omega
      rcases hm4 with h' | h'
      · rw [ite_eq_right (by omega), ite_eq_left h', one_mul]
        exact (jacobiSym.quadratic_reciprocity_one_mod_four h' hPodd).symm
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          jacobiSym.quadratic_reciprocity_three_mod_four h h']
        ring
  rw [hJ, ← hn_eq]
  push_cast
  rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_two hPodd]


lemma kronecker_eq_chi8 (D : ℤ) {n : ℕ} (hn : n ≠ 0) :
    kronecker D n = ZMod.χ₈ (D : ZMod 8) ^ n.factorization 2 *
      jacobiSym D (n / 2 ^ n.factorization 2) := by
  unfold kronecker
  rw [ite_eq_right hn]
  congr 2
  split_ifs with h
  · rw [ZMod.χ₈_int_eq_if_mod_eight, ite_eq_left (by rcases h with ⟨t, rfl⟩; omega)]
  · rfl

lemma kronecker_mul_left (a b : ℤ) (n : ℕ) :
    kronecker (a * b) n = kronecker a n * kronecker b n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kronecker]
  rw [kronecker_eq_chi8 _ hn, kronecker_eq_chi8 _ hn, kronecker_eq_chi8 _ hn, Int.cast_mul,
    map_mul, jacobiSym.mul_left, mul_pow]
  ring

lemma kronecker_mul_right (D : ℤ) (n₁ n₂ : ℕ) :
    kronecker D (n₁ * n₂) = kronecker D n₁ * kronecker D n₂ := by
  rcases eq_or_ne n₁ 0 with rfl | h₁
  · simp [kronecker]
  rcases eq_or_ne n₂ 0 with rfl | h₂
  · simp [kronecker]
  rw [kronecker_eq_chi8 _ h₁, kronecker_eq_chi8 _ h₂, kronecker_eq_chi8 _ (mul_ne_zero h₁ h₂),
    Nat.ordCompl_mul, Nat.factorization_mul h₁ h₂, Finsupp.add_apply, pow_add]
  have : NeZero (n₁ / 2 ^ n₁.factorization 2) := ⟨(Nat.ordCompl_pos 2 h₁).ne'⟩
  have : NeZero (n₂ / 2 ^ n₂.factorization 2) := ⟨(Nat.ordCompl_pos 2 h₂).ne'⟩
  rw [jacobiSym.mul_right]
  ring

lemma kronecker_congr {D D' : ℤ} {n : ℕ} (h : D ≡ D' [ZMOD ((8 * n : ℕ) : ℤ)]) :
    kronecker D n = kronecker D' n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kronecker]
  rw [kronecker_eq_chi8 _ hn, kronecker_eq_chi8 _ hn]
  have h8 : (D : ZMod 8) = (D' : ZMod 8) := by
    rw [ZMod.intCast_eq_intCast_iff]
    push_cast at h
    exact Int.ModEq.of_mul_right _ h
  have hm : D % ((n / 2 ^ n.factorization 2 : ℕ) : ℤ) =
      D' % ((n / 2 ^ n.factorization 2 : ℕ) : ℤ) := by
    refine Int.ModEq.of_dvd ?_ h
    exact Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_right (Nat.ordCompl_dvd n 2) 8)
  rw [h8, jacobiSym.mod_left' hm]

lemma kronecker_abs_le (D : ℤ) (n : ℕ) : |kronecker D n| ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kronecker]
  rw [kronecker_eq_chi8 _ hn, abs_mul, abs_pow]
  have h1 : |ZMod.χ₈ (D : ZMod 8)| ≤ 1 := by
    rw [ZMod.χ₈_int_eq_if_mod_eight]; split_ifs <;> simp
  have h2 : |jacobiSym D (n / 2 ^ n.factorization 2)| ≤ 1 := by
    rcases jacobiSym.trichotomy D (n / 2 ^ n.factorization 2) with h | h | h <;> rw [h] <;> simp
  calc |ZMod.χ₈ (D : ZMod 8)| ^ n.factorization 2 * |jacobiSym D (n / 2 ^ n.factorization 2)|
      ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) h1) h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma kronecker_odd {n : ℕ} (hn : ¬ 2 ∣ n) (D : ℤ) : kronecker D n = jacobiSym D n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero 2)
  rw [kronecker_eq_chi8 _ hn0, Nat.factorization_eq_zero_of_not_dvd hn]
  simp

lemma kronecker_one_left {n : ℕ} (hn : n ≠ 0) : kronecker 1 n = 1 := by
  rw [kronecker_eq_chi8 _ hn]
  simp [jacobiSym.one_left]

/-- For a nonsquare `n ≥ 1` there is `a` coprime to `8n` with `(a/n) = -1`. -/
lemma exists_kronecker_eq_neg_one {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) :
    ∃ a : ℕ, Nat.Coprime a (8 * n) ∧ kronecker a n = -1 := by
  obtain ⟨q, hq, he⟩ : ∃ q : ℕ, q.Prime ∧ ¬ Even (n.factorization q) := by
    by_contra h
    apply hsq
    rw [Nat.isSquare_iff_even_factorization]
    intro p hp
    by_contra h'
    exact h ⟨p, hp, h'⟩
  have hn_eq : q ^ n.factorization q * (n / q ^ n.factorization q) = n :=
    Nat.ordProj_mul_ordCompl_eq_self n q
  have hqn' : ¬ q ∣ n / q ^ n.factorization q := Nat.not_dvd_ordCompl hq hn
  have hn'0 : n / q ^ n.factorization q ≠ 0 := (Nat.ordCompl_pos q hn).ne'
  have he_odd : Odd (n.factorization q) := Nat.not_even_iff_odd.1 he
  generalize n / q ^ n.factorization q = n' at hn_eq hqn' hn'0
  generalize n.factorization q = e at hn_eq he_odd
  subst hn_eq
  rcases eq_or_ne q 2 with rfl | hq2
  · refine ⟨1 + 4 * n', ?_, ?_⟩
    · have h2 : Nat.Coprime (1 + 4 * n') 2 := by
        rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
        omega
      have h3 : Nat.Coprime (1 + 4 * n') n' := by
        rw [Nat.coprime_comm, Nat.coprime_add_mul_right_right]
        exact Nat.coprime_one_right _
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2)
        (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2) h3)
    · rw [kronecker_mul_right, kronecker_odd hqn']
      rw [kronecker_eq_chi8 _ (pow_ne_zero _ two_ne_zero), Nat.Prime.factorization_pow hq]
      simp only [Finsupp.single_eq_same, Nat.div_self (pow_pos two_pos _), jacobiSym.one_right,
        mul_one]
      have hn'odd : n' % 2 = 1 := by omega
      have hχ : ZMod.χ₈ (((1 + 4 * n' : ℕ) : ℤ) : ZMod 8) = -1 := by
        rw [ZMod.χ₈_int_eq_if_mod_eight]
        push_cast
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hχ, he_odd.neg_one_pow, neg_one_mul, jacobiSym.mod_left' (a₂ := 1), jacobiSym.one_left]
      push_cast
      rw [Int.add_mul_emod_self_right]
  · have := Fact.mk hq
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod q)
      (by rw [ZMod.ringChar_zmod_n]; exact hq2)
    have hqodd : ¬ q ∣ 8 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by norm_num; exact h))
      exact hq2 this
    have hcop : Nat.Coprime (8 * n') q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro h
      rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact hqodd h
      · exact hqn' h
    obtain ⟨a, ha₁, ha₂⟩ := Nat.chineseRemainder hcop 1 r.val
    have har : (a : ZMod q) = r := by
      rw [(ZMod.natCast_eq_natCast_iff' a r.val q).mpr ha₂, ZMod.natCast_zmod_val]
    have hJ : jacobiSym a q = -1 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff, Int.cast_natCast, har]
      exact hr
    have hcq : Nat.Coprime a q := by
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      intro h
      apply hr
      rw [← har, (ZMod.natCast_eq_zero_iff a q).2 h]
      exact ⟨0, by ring⟩
    have hc8 : Nat.Coprime a (8 * n') := by
      unfold Nat.Coprime
      rw [ha₁.gcd_eq, Nat.gcd_one_left]
    refine ⟨a, ?_, ?_⟩
    · rw [show 8 * (q ^ e * n') = q ^ e * (8 * n') by ring]
      exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hcq) hc8
    · have hq2' : ¬ 2 ∣ q ^ e := by
        intro h
        exact hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1
          (Nat.prime_two.dvd_of_dvd_pow h)).symm
      have hmod : (a : ℤ) ≡ 1 [ZMOD ((8 * n' : ℕ) : ℤ)] := by
        unfold Int.ModEq
        exact_mod_cast ha₁
      rw [kronecker_mul_right, kronecker_odd hq2', jacobiSym.pow_right, hJ, he_odd.neg_one_pow,
        kronecker_congr hmod, kronecker_one_left hn'0, mul_one]

/-- `D ↦ (D/n)` has mean zero over a period `8n` for nonsquare `n`. -/
lemma sum_range_kronecker_eq_zero {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) (c : ℤ) :
    ∑ i ∈ range (8 * n), kronecker (c + i) n = 0 := by
  obtain ⟨a, ha, hka⟩ := exists_kronecker_eq_neg_one hn hsq
  have : NeZero (8 * n) := ⟨by omega⟩
  have hval : ∀ D : ℤ, kronecker (((D : ZMod (8 * n)).val : ℕ) : ℤ) n = kronecker D n := by
    intro D
    apply kronecker_congr
    rw [ZMod.val_intCast]
    exact Int.mod_modEq _ _
  set g : ZMod (8 * n) → ℤ := fun x => kronecker ((x.val : ℕ) : ℤ) n with hg
  have h1 : ∑ i ∈ range (8 * n), kronecker (c + i) n = ∑ x : ZMod (8 * n), g x := by
    refine Finset.sum_nbij' (fun i : ℕ => (((c + i : ℤ)) : ZMod (8 * n)))
      (fun x => (x - (c : ZMod (8 * n))).val) (fun _ _ => mem_univ _) ?_ ?_ ?_ ?_
    · intro x _
      exact mem_range.2 (ZMod.val_lt _)
    · intro i hi
      have : ((c + i : ℤ) : ZMod (8 * n)) - (c : ZMod (8 * n)) = (i : ZMod (8 * n)) := by
        push_cast; ring
      simp only [this, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (mem_range.1 hi)
    · intro x _
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    · intro i _
      simp only [hg]
      rw [hval]
  have h2 : ∀ x : ZMod (8 * n), g ((ZMod.unitOfCoprime a ha : ZMod (8 * n)) * x) = - g x := by
    intro x
    have hx : (ZMod.unitOfCoprime a ha : ZMod (8 * n)) * x =
        (((a : ℤ) * ((x.val : ℕ) : ℤ) : ℤ) : ZMod (8 * n)) := by
      rw [ZMod.coe_unitOfCoprime]
      push_cast
      rw [ZMod.natCast_zmod_val]
    simp only [hg]
    rw [hx, hval, kronecker_mul_left, hka, neg_one_mul]
  have h3 : ∑ x : ZMod (8 * n), g x = - ∑ x : ZMod (8 * n), g x := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp (Units.mulLeft (ZMod.unitOfCoprime a ha)) g]
    exact Finset.sum_congr rfl fun x _ => h2 x
  rw [h1]
  linarith

/-- Partial sums of `D ↦ (D/n)` over consecutive integers are at most `8n` for nonsquare `n`. -/
lemma abs_sum_range_kronecker_le {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) (L : ℕ) :
    ∀ c : ℤ, |∑ i ∈ range L, kronecker (c + i) n| ≤ 8 * n := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro c
    rcases lt_or_ge L (8 * n) with hL | hL
    · calc |∑ i ∈ range L, kronecker (c + i) n| ≤ ∑ i ∈ range L, |kronecker (c + i) n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range L, (1 : ℤ) := Finset.sum_le_sum fun i _ => kronecker_abs_le _ _
        _ = L := by simp
        _ ≤ 8 * n := by exact_mod_cast hL.le
    · obtain ⟨L', rfl⟩ := Nat.exists_eq_add_of_le hL
      rw [Finset.sum_range_add, sum_range_kronecker_eq_zero hn hsq, zero_add]
      have := ih L' (by omega) (c + (8 * n : ℕ))
      simpa [add_assoc] using this

lemma sum_Ioc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℤ → M) (A B : ℤ) :
    ∑ D ∈ Ioc A B, f D = ∑ i ∈ range (B - A).toNat, f (A + 1 + i) := by
  refine Finset.sum_nbij' (fun D => (D - A - 1).toNat) (fun i => A + 1 + i) ?_ ?_ ?_ ?_ ?_
  · intro D hD; rw [mem_Ioc] at hD; rw [mem_range]; omega
  · intro i hi; rw [mem_range] at hi; rw [mem_Ioc]; omega
  · intro D hD; rw [mem_Ioc] at hD; omega
  · intro i _; omega
  · intro D hD; rw [mem_Ioc] at hD; congr 1; omega

lemma sum_filter_dvd_Ioc {M : Type*} [AddCommMonoid M] (f : ℤ → M) (A B : ℤ) {m : ℤ}
    (hm : 0 < m) :
    ∑ D ∈ (Ioc A B).filter (fun D => m ∣ D), f D = ∑ t ∈ Ioc (A / m) (B / m), f (m * t) := by
  refine Finset.sum_nbij' (fun D => D / m) (fun t => m * t) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rw [mem_filter, mem_Ioc] at hD
    obtain ⟨⟨h1, h2⟩, h3⟩ := hD
    rw [mem_Ioc]
    refine ⟨?_, Int.ediv_le_ediv hm h2⟩
    rw [Int.ediv_lt_iff_lt_mul hm, Int.ediv_mul_cancel h3]
    exact h1
  · intro t ht
    rw [mem_Ioc] at ht
    rw [mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right m t⟩
    · have := (Int.ediv_lt_iff_lt_mul hm).1 ht.1; linarith
    · have := (Int.le_ediv_iff_mul_le hm).1 ht.2; linarith
  · intro D hD
    rw [mem_filter] at hD
    exact Int.mul_ediv_cancel' hD.2
  · intro t _
    exact Int.mul_ediv_cancel_left t hm.ne'
  · intro D hD
    rw [mem_filter] at hD
    rw [Int.mul_ediv_cancel' hD.2]

lemma abs_sum_Ioc_kronecker_le {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) (A B : ℤ) :
    |∑ D ∈ Ioc A B, kronecker D n| ≤ 8 * n := by
  rw [sum_Ioc_eq_sum_range]
  exact abs_sum_range_kronecker_le hn hsq _ _

lemma abs_sum_filter_dvd_kronecker_le {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n) (A B : ℤ)
    {m : ℤ} (hm : 0 < m) :
    |∑ D ∈ (Ioc A B).filter (fun D => m ∣ D), kronecker D n| ≤ 8 * n := by
  rw [sum_filter_dvd_Ioc _ _ _ hm]
  simp_rw [kronecker_mul_left]
  rw [← Finset.mul_sum, abs_mul]
  calc |kronecker m n| * |∑ t ∈ Ioc (A / m) (B / m), kronecker t n| ≤ 1 * (8 * n) :=
        mul_le_mul (kronecker_abs_le _ _) (abs_sum_Ioc_kronecker_le hn hsq _ _) (abs_nonneg _)
          zero_le_one
    _ = 8 * n := one_mul _

lemma card_filter_dvd_Ioc {A B : ℤ} (hAB : A ≤ B) {m : ℤ} (hm : 0 < m) :
    |((((Ioc A B).filter (fun D => m ∣ D)).card : ℕ) : ℝ) - ((B : ℝ) - A) / m| ≤ 1 := by
  have hc : (((Ioc A B).filter (fun D => m ∣ D)).card : ℤ) = B / m - A / m := by
    rw [Finset.card_eq_sum_ones, sum_filter_dvd_Ioc (fun _ => 1) A B hm, ← Finset.card_eq_sum_ones,
      Int.card_Ioc]
    have := Int.ediv_le_ediv hm hAB
    omega
  have hc' : ((((Ioc A B).filter (fun D => m ∣ D)).card : ℕ) : ℝ) = ((B / m - A / m : ℤ) : ℝ) := by
    rw [← hc]; norm_cast
  rw [hc']
  have hA := Int.mul_ediv_add_emod A m
  have hB := Int.mul_ediv_add_emod B m
  have hA0 := Int.emod_nonneg A hm.ne'
  have hB0 := Int.emod_nonneg B hm.ne'
  have hA1 := Int.emod_lt_of_pos A hm
  have hB1 := Int.emod_lt_of_pos B hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have key : ((B / m - A / m : ℤ) : ℝ) - ((B : ℝ) - A) / m = ((A % m : ℤ) - (B % m : ℤ) : ℝ) / m := by
    have hA' : (A : ℝ) = m * ((A / m : ℤ) : ℝ) + ((A % m : ℤ) : ℝ) := by exact_mod_cast hA.symm
    have hB' : (B : ℝ) = m * ((B / m : ℤ) : ℝ) + ((B % m : ℤ) : ℝ) := by exact_mod_cast hB.symm
    rw [hA', hB']
    field_simp
    push_cast
    ring
  rw [key, abs_div, abs_of_pos hmR, div_le_one hmR, abs_le]
  have e1 : ((A % m : ℤ) : ℝ) - ((B % m : ℤ) : ℝ) = ((A % m - B % m : ℤ) : ℝ) := by push_cast; ring
  rw [e1]
  constructor
  · have : -m ≤ A % m - B % m := by omega
    exact_mod_cast this
  · have : A % m - B % m ≤ m := by omega
    exact_mod_cast this

/-! ## The range `auxRange X` -/

lemma auxRange_eq {X : ℝ} (hX : 0 ≤ X) :
    auxRange X = Ioc ⌊X⌋ ⌊2 * X⌋ ∪ Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1) := by
  have h0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.2 hX
  have h3 : ⌊X⌋ ≤ ⌊2 * X⌋ := Int.floor_mono (by linarith)
  ext D
  simp only [auxRange, mem_filter, mem_Icc, mem_union, mem_Ioc, ← Int.floor_lt, ← Int.cast_abs,
    ← Int.le_floor]
  rcases le_or_gt 0 D with hD | hD
  · rw [abs_of_nonneg hD]; omega
  · rw [abs_of_neg hD]; omega

lemma disjoint_auxParts {X : ℝ} (hX : 0 ≤ X) :
    Disjoint (Ioc ⌊X⌋ ⌊2 * X⌋) (Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)) := by
  rw [Finset.disjoint_left]
  intro D h1 h2
  rw [mem_Ioc] at h1 h2
  have := Int.floor_nonneg.2 hX
  omega

lemma sum_auxRange_filter {M : Type*} [AddCommMonoid M] {X : ℝ} (hX : 0 ≤ X) (p : ℤ → Prop)
    [DecidablePred p] (f : ℤ → M) :
    ∑ D ∈ (auxRange X).filter p, f D = ∑ D ∈ (Ioc ⌊X⌋ ⌊2 * X⌋).filter p, f D +
      ∑ D ∈ (Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)).filter p, f D := by
  rw [auxRange_eq hX, Finset.filter_union,
    Finset.sum_union (Finset.disjoint_filter_filter (disjoint_auxParts hX))]

lemma sum_auxRange {M : Type*} [AddCommMonoid M] {X : ℝ} (hX : 0 ≤ X) (f : ℤ → M) :
    ∑ D ∈ auxRange X, f D = ∑ D ∈ Ioc ⌊X⌋ ⌊2 * X⌋, f D +
      ∑ D ∈ Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1), f D := by
  rw [auxRange_eq hX, Finset.sum_union (disjoint_auxParts hX)]

/-- `K = ⌊2X⌋ - ⌊X⌋`, the length of each half of `auxRange X`. -/
noncomputable def auxK (X : ℝ) : ℝ := ((⌊2 * X⌋ - ⌊X⌋ : ℤ) : ℝ)

lemma auxK_ge (X : ℝ) : X - 1 ≤ auxK X := by
  unfold auxK
  have h1 := Int.lt_floor_add_one (2 * X)
  have h2 := Int.floor_le X
  push_cast
  linarith

lemma auxK_le (X : ℝ) : auxK X ≤ X + 1 := by
  unfold auxK
  have h1 := Int.floor_le (2 * X)
  have h2 := Int.lt_floor_add_one X
  push_cast
  linarith

lemma card_auxRange {X : ℝ} (hX : 0 ≤ X) : ((auxRange X).card : ℝ) = 2 * auxK X := by
  rw [auxRange_eq hX, Finset.card_union_of_disjoint (disjoint_auxParts hX), Int.card_Ioc,
    Int.card_Ioc, auxK]
  have h3 : ⌊X⌋ ≤ ⌊2 * X⌋ := Int.floor_mono (by linarith)
  have hc : (((⌊2 * X⌋ - ⌊X⌋).toNat + (-⌊X⌋ - 1 - (-⌊2 * X⌋ - 1)).toNat : ℕ) : ℤ) =
      2 * (⌊2 * X⌋ - ⌊X⌋) := by omega
  exact_mod_cast hc

lemma abs_sum_aux_kronecker_le {X : ℝ} (hX : 0 ≤ X) {n : ℕ} (hn : n ≠ 0) (hsq : ¬ IsSquare n)
    {m : ℤ} (hm : 0 < m) :
    |∑ D ∈ (auxRange X).filter (fun D => m ∣ D), (kronecker D n : ℝ)| ≤ 16 * n := by
  rw [sum_auxRange_filter hX]
  have h1 := abs_sum_filter_dvd_kronecker_le hn hsq ⌊X⌋ ⌊2 * X⌋ hm
  have h2 := abs_sum_filter_dvd_kronecker_le hn hsq (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1) hm
  have h1' : |∑ D ∈ (Ioc ⌊X⌋ ⌊2 * X⌋).filter (fun D => m ∣ D), (kronecker D n : ℝ)| ≤ 8 * n := by
    rw [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast h1
  have h2' : |∑ D ∈ (Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)).filter (fun D => m ∣ D),
      (kronecker D n : ℝ)| ≤ 8 * n := by
    rw [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast h2
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 8 * (n : ℝ) + 8 * n := add_le_add h1' h2'
    _ = 16 * n := by ring

lemma card_aux_filter_dvd {X : ℝ} (hX : 0 ≤ X) {m : ℤ} (hm : 0 < m) :
    |(((auxRange X).filter (fun D => m ∣ D)).card : ℝ) - 2 * auxK X / m| ≤ 2 := by
  have h3 : ⌊X⌋ ≤ ⌊2 * X⌋ := Int.floor_mono (by linarith)
  rw [auxRange_eq hX, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (disjoint_auxParts hX))]
  have h1 := card_filter_dvd_Ioc h3 hm
  have h2 := card_filter_dvd_Ioc (A := -⌊2 * X⌋ - 1) (B := -⌊X⌋ - 1) (by omega) hm
  have e : 2 * auxK X / m = ((⌊2 * X⌋ : ℝ) - ⌊X⌋) / m +
      (((-⌊X⌋ - 1 : ℤ) : ℝ) - ((-⌊2 * X⌋ - 1 : ℤ) : ℝ)) / m := by
    unfold auxK; push_cast; ring
  rw [e]
  push_cast at h1 h2 ⊢
  calc _ = |(((#(filter (fun D => m ∣ D) (Ioc ⌊X⌋ ⌊2 * X⌋)) : ℕ) : ℝ) -
        ((⌊2 * X⌋ : ℝ) - ⌊X⌋) / m) + ((((#(filter (fun D => m ∣ D)
          (Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)))) : ℕ) : ℝ) -
        ((-(⌊X⌋ : ℝ) - 1) - (-(⌊2 * X⌋ : ℝ) - 1)) / m)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 h2
    _ = 2 := by norm_num

/-! ## Squarefree integers in a residue class -/

lemma card_filter_modEq_Ioc {A B : ℤ} (hAB : A ≤ B) {m : ℤ} (hm : 0 < m) (v : ℤ) :
    |((((Ioc A B).filter (fun D => D ≡ v [ZMOD m])).card : ℕ) : ℝ) - ((B : ℝ) - A) / m| ≤ 1 := by
  have hc : ((Ioc A B).filter (fun D => D ≡ v [ZMOD m])).card =
      ((Ioc (A - v) (B - v)).filter (fun D => m ∣ D)).card := by
    refine Finset.card_nbij' (fun D => D - v) (fun E => E + v) ?_ ?_ ?_ ?_
    · intro D hD
      dsimp only
      rw [Finset.mem_coe, mem_filter, mem_Ioc] at hD
      rw [Finset.mem_coe, mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have := Int.modEq_iff_dvd.1 hD.2
      rw [← dvd_neg]; convert this using 1; ring
    · intro E hE
      dsimp only
      rw [Finset.mem_coe, mem_filter, mem_Ioc] at hE
      rw [Finset.mem_coe, mem_filter, mem_Ioc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Int.modEq_iff_dvd, ← dvd_neg]; convert hE.2 using 1; ring
    · intro D _; simp
    · intro E _; simp
  rw [hc]
  have := card_filter_dvd_Ioc (A := A - v) (B := B - v) (by omega) hm
  push_cast at this
  convert this using 3
  ring

lemma sum_inv_odd_sq_le (J : ℕ) :
    ∑ j ∈ Icc 1 J, (1 : ℝ) / ((2 * j + 1) ^ 2) ≤ (1 : ℝ) / 4 - 1 / (4 * ((J : ℝ) + 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have key : (1 : ℝ) / ((2 * ((J + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
        1 / (4 * ((J : ℝ) + 1)) - 1 / (4 * ((J : ℝ) + 1 + 1)) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

lemma card_squarefree_Ioc_ge {A B : ℤ} (hAB : A ≤ B) {v : ℤ} (hv : v % 2 = 1) (R : ℕ)
    (hR : ∀ D ∈ Ioc A B, D.natAbs ≤ R) :
    ((B : ℝ) - A) / 8 - Nat.sqrt R - 1 ≤
      (((Ioc A B).filter (fun D => D ≡ v [ZMOD 4] ∧ Squarefree D)).card : ℝ) := by
  set T := (Ioc A B).filter (fun D => D ≡ v [ZMOD 4]) with hT
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun D => Squarefree D)
  have hgood : (Ioc A B).filter (fun D => D ≡ v [ZMOD 4] ∧ Squarefree D) =
      T.filter (fun D => Squarefree D) := by
    rw [hT, Finset.filter_filter]
  set bad := T.filter (fun D => ¬ Squarefree D)
  have hTc := card_filter_modEq_Ioc hAB (by norm_num : (0 : ℤ) < 4) v
  rw [← hT] at hTc
  -- the bad set is covered by classes `q² mod 2q²`, `q = 2j + 1`
  set U : ℕ → Finset ℤ := fun j =>
    (Ioc A B).filter (fun D => D ≡ ((2 * j + 1) ^ 2 : ℕ) [ZMOD ((2 * (2 * j + 1) ^ 2 : ℕ) : ℤ)])
  have hcover : bad ⊆ (Icc 1 (Nat.sqrt R)).biUnion U := by
    intro D hD
    simp only [bad, hT, mem_filter] at hD
    obtain ⟨⟨hDI, hD4⟩, hDsq⟩ := hD
    have hDodd : D % 2 = 1 := by
      have := Int.emod_emod_of_dvd D (by norm_num : (2 : ℤ) ∣ 4)
      unfold Int.ModEq at hD4
      omega
    rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree] at hDsq
    push Not at hDsq
    obtain ⟨q, hq, hqD⟩ := hDsq
    have hqD' : ((q * q : ℕ) : ℤ) ∣ D := Int.natCast_dvd.2 hqD
    have hq2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨t, ht⟩ := hqD'
      push_cast at ht
      omega
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = 2 * j + 1 := by
      rcases hq.eq_two_or_odd' with h | ⟨j, hj⟩
      · exact absurd h hq2
      · exact ⟨j, hj⟩
    have hj1 : 1 ≤ j := by
      by_contra h
      have : j = 0 := by omega
      subst this
      exact Nat.not_prime_one hq
    have hD0 : D.natAbs ≠ 0 := by omega
    have hle : (2 * j + 1) * (2 * j + 1) ≤ R :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hqD).trans (hR D hDI)
    rw [mem_biUnion]
    refine ⟨j, mem_Icc.2 ⟨hj1, ?_⟩, ?_⟩
    · have := Nat.le_sqrt.2 hle
      omega
    · simp only [U, mem_filter]
      refine ⟨hDI, ?_⟩
      obtain ⟨t, ht⟩ := hqD'
      rw [Int.modEq_iff_dvd]
      have htodd : t % 2 = 1 := by
        rw [ht] at hDodd
        push_cast at hDodd
        rcases Int.emod_two_eq_zero_or_one t with h | h
        · exfalso
          have : (2 : ℤ) ∣ t := Int.dvd_of_emod_eq_zero h
          obtain ⟨s, hs⟩ := this
          rw [hs] at hDodd
          have : ((2 * (j : ℤ) + 1) * (2 * j + 1) * (2 * s)) % 2 = 0 := by
            rw [show (2 * (j : ℤ) + 1) * (2 * j + 1) * (2 * s) = 2 * ((2 * j + 1) * (2 * j + 1) * s)
              by ring]
            exact Int.mul_emod_right _ _
          omega
        · exact h
      obtain ⟨s, hs⟩ : (2 : ℤ) ∣ t - 1 := by omega
      refine ⟨-s, ?_⟩
      rw [ht]
      push_cast
      have : t = 2 * s + 1 := by omega
      rw [this]
      ring
  have hbad : (bad.card : ℝ) ≤ ((B : ℝ) - A) / 8 + Nat.sqrt R := by
    have h1 : (bad.card : ℝ) ≤ ∑ j ∈ Icc 1 (Nat.sqrt R), ((U j).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h2 : ∀ j ∈ Icc 1 (Nat.sqrt R), ((U j).card : ℝ) ≤
        ((B : ℝ) - A) / 2 * (1 / ((2 * j + 1) ^ 2)) + 1 := by
      intro j _
      have hm : (0 : ℤ) < ((2 * (2 * j + 1) ^ 2 : ℕ) : ℤ) := by positivity
      have := card_filter_modEq_Ioc hAB hm (((2 * j + 1) ^ 2 : ℕ) : ℤ)
      have e : ((B : ℝ) - A) / (((2 * (2 * j + 1) ^ 2 : ℕ) : ℤ) : ℝ) =
          ((B : ℝ) - A) / 2 * (1 / ((2 * j + 1) ^ 2)) := by
        push_cast; field_simp
      rw [e] at this
      have := (abs_le.1 this).2
      simp only [U]
      linarith
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h3
    have h4 := sum_inv_odd_sq_le (Nat.sqrt R)
    have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by
      have : (A : ℝ) ≤ B := by exact_mod_cast hAB
      linarith
    have h5 : ∑ j ∈ Icc 1 (Nat.sqrt R), (1 : ℝ) / ((2 * j + 1) ^ 2) ≤ 1 / 4 := by
      have : (0 : ℝ) ≤ 1 / (4 * ((Nat.sqrt R : ℝ) + 1)) := by positivity
      linarith
    simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one] at h3
    nlinarith
  rw [hgood]
  have hsplit' : ((T.filter (fun D => Squarefree D)).card : ℝ) + bad.card = T.card := by
    exact_mod_cast hsplit
  have := (abs_le.1 hTc).1
  linarith

/-! ## The discriminant samples -/

lemma one_div_le_log_mul_rpow {X : ℝ} (hX : 3 ≤ X) : 1 / X ≤ Real.log X * X ^ (-(9 / 10 : ℝ)) := by
  have hX1 : 1 ≤ X := by linarith
  have hlog : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have h1 : X ^ (-(1 : ℝ)) ≤ X ^ (-(9 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  rw [Real.rpow_neg_one] at h1
  have h2 : 0 ≤ X ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg (by linarith) _
  rw [one_div]
  nlinarith

lemma mem_points_disc {σ : Option Bool} {X : ℝ} {D : ℤ} (hX : 1 ≤ X) (h4 : D ≡ 1 [ZMOD 4])
    (hsq : Squarefree D) (h1 : ⌊X⌋ < |D|) (h2 : |D| ≤ ⌊2 * X⌋) (hs : signOK σ D) :
    D ∈ (Sample.disc σ).points X := by
  have hX1 : 1 ≤ ⌊X⌋ := Int.le_floor.2 (by exact_mod_cast hX)
  simp only [Sample.points, mem_filter, mem_Icc]
  refine ⟨abs_le.1 h2, ⟨?_, Or.inl ⟨?_, hsq⟩⟩, Int.floor_lt.1 h1, ?_, hs⟩
  · rintro rfl; simp at h1; omega
  · unfold Int.ModEq at h4; omega
  · have := Int.le_floor.1 h2; exact_mod_cast this

lemma points_disc_subset_auxRange (σ : Option Bool) (X : ℝ) :
    (Sample.disc σ).points X ⊆ auxRange X := by
  intro D hD
  simp only [Sample.points, mem_filter] at hD
  simp only [auxRange, mem_filter]
  exact ⟨hD.1, hD.2.2.1, hD.2.2.2.1⟩

lemma sqrt_floor_le {X : ℝ} (hX : 10000 ≤ X) : (Nat.sqrt (⌊2 * X⌋.toNat) : ℝ) ≤ X / 32 := by
  have h1 : ((⌊2 * X⌋.toNat : ℕ) : ℝ) ≤ 2 * X := by
    have h0 : 0 ≤ ⌊2 * X⌋ := Int.floor_nonneg.2 (by linarith)
    have : ((⌊2 * X⌋.toNat : ℕ) : ℤ) = ⌊2 * X⌋ := Int.toNat_of_nonneg h0
    have h3 : (((⌊2 * X⌋.toNat : ℕ) : ℤ) : ℝ) ≤ 2 * X := by rw [this]; exact Int.floor_le _
    exact_mod_cast h3
  calc (Nat.sqrt (⌊2 * X⌋.toNat) : ℝ) ≤ Real.sqrt ((⌊2 * X⌋.toNat : ℕ) : ℝ) :=
        Real.nat_sqrt_le_real_sqrt
    _ ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt h1
    _ ≤ X / 32 := by
        rw [Real.sqrt_le_iff]
        constructor
        · linarith
        · nlinarith

lemma card_points_disc_ge (σ : Option Bool) {X : ℝ} (hX : 10000 ≤ X) :
    X / 16 ≤ (((Sample.disc σ).points X).card : ℝ) := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hK := auxK_ge X
  have hsqrt := sqrt_floor_le hX
  have h3 : ⌊X⌋ ≤ ⌊2 * X⌋ := Int.floor_mono (by linarith)
  have h0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.2 hX0
  -- positive and negative good sets
  have hpos : X / 16 ≤ (((Ioc ⌊X⌋ ⌊2 * X⌋).filter
      (fun D => D ≡ 1 [ZMOD 4] ∧ Squarefree D)).card : ℝ) := by
    have := card_squarefree_Ioc_ge h3 (v := 1) (by norm_num) (⌊2 * X⌋.toNat) (by
      intro D hD; rw [mem_Ioc] at hD; omega)
    have e : ((⌊2 * X⌋ : ℤ) : ℝ) - ((⌊X⌋ : ℤ) : ℝ) = auxK X := by unfold auxK; push_cast; ring
    rw [e] at this
    linarith
  have hneg : X / 16 ≤ (((Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)).filter
      (fun D => D ≡ 1 [ZMOD 4] ∧ Squarefree D)).card : ℝ) := by
    have := card_squarefree_Ioc_ge (A := -⌊2 * X⌋ - 1) (B := -⌊X⌋ - 1) (by omega) (v := 1)
      (by norm_num) (⌊2 * X⌋.toNat) (by intro D hD; rw [mem_Ioc] at hD; omega)
    have e : ((-⌊X⌋ - 1 : ℤ) : ℝ) - ((-⌊2 * X⌋ - 1 : ℤ) : ℝ) = auxK X := by
      unfold auxK; push_cast; ring
    rw [e] at this
    linarith
  have sub_pos : ∀ σ' : Option Bool, (∀ D : ℤ, 0 < D → signOK σ' D) →
      (Ioc ⌊X⌋ ⌊2 * X⌋).filter (fun D => D ≡ 1 [ZMOD 4] ∧ Squarefree D) ⊆
        (Sample.disc σ').points X := by
    intro σ' hσ' D hD
    rw [mem_filter, mem_Ioc] at hD
    have hDpos : 0 < D := by omega
    exact mem_points_disc hX1 hD.2.1 hD.2.2 (by rw [abs_of_pos hDpos]; omega)
      (by rw [abs_of_pos hDpos]; omega) (hσ' D hDpos)
  have sub_neg : (Ioc (-⌊2 * X⌋ - 1) (-⌊X⌋ - 1)).filter
      (fun D => D ≡ 1 [ZMOD 4] ∧ Squarefree D) ⊆ (Sample.disc (some false)).points X := by
    intro D hD
    rw [mem_filter, mem_Ioc] at hD
    have hDneg : D < 0 := by omega
    exact mem_points_disc hX1 hD.2.1 hD.2.2 (by rw [abs_of_neg hDneg]; omega)
      (by rw [abs_of_neg hDneg]; omega) hDneg
  rcases σ with _ | _ | _
  · exact hpos.trans (by exact_mod_cast Finset.card_le_card (sub_pos none (fun _ _ => trivial)))
  · exact hneg.trans (by exact_mod_cast Finset.card_le_card sub_neg)
  · exact hpos.trans (by exact_mod_cast Finset.card_le_card (sub_pos (some true) (fun _ h => h)))

/-- **Lemma 4.1, discriminant samples**: the uniform measure on `auxRange X`. -/
theorem lemma_4_1_disc (σ : Option Bool) :
    ∃ C₀ C₁ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ w : ℤ → ℝ, IsAuxMeasure X C₀ w ∧
      ∀ E : Finset ℤ, E ⊆ (Sample.disc σ).points X →
        ((E.card : ℝ) / (((Sample.disc σ).points X).card : ℝ)) ≤
          C₁ * ∑ D ∈ E.image (Sample.disc σ).toAux, w D := by
  refine ⟨16, 64, 10000, fun X hX => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hX3 : 3 ≤ X := by linarith
  have hN : ((auxRange X).card : ℝ) = 2 * auxK X := card_auxRange hX0
  have hK := auxK_ge X
  have hKX : auxK X ≤ X + 1 := auxK_le X
  set N : ℝ := ((auxRange X).card : ℝ) with hNdef
  have hNpos : 0 < N := by linarith
  have hNX : X ≤ N := by linarith
  have hlog := one_div_le_log_mul_rpow hX3
  have hXpos : 0 < X := by linarith
  refine ⟨fun D => if D ∈ auxRange X then 1 / N else 0, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro D; dsimp only; split_ifs <;> positivity
  · intro D hD; simp [hD]
  · rw [Finset.sum_congr rfl (fun D hD => ite_eq_left hD), Finset.sum_const, nsmul_eq_mul,
      ← hNdef]
    field_simp
  · intro n hn hsq
    have hn0 : n ≠ 0 := by omega
    have e : ∑ D ∈ auxRange X, (if D ∈ auxRange X then 1 / N else 0) * (kronecker D n : ℝ) =
        (1 / N) * ∑ D ∈ (auxRange X).filter (fun D => (1 : ℤ) ∣ D), (kronecker D n : ℝ) := by
      rw [Finset.filter_true_of_mem (fun D _ => one_dvd D), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun D hD => by rw [ite_eq_left hD])
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / N)]
    have hb := abs_sum_aux_kronecker_le hX0 hn0 hsq (m := 1) one_pos
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc 1 / N * |∑ D ∈ (auxRange X).filter (fun D => (1 : ℤ) ∣ D), (kronecker D n : ℝ)|
        ≤ 1 / N * (16 * n) := by gcongr
      _ ≤ 1 / X * (16 * n) := by gcongr
      _ ≤ (Real.log X * X ^ (-(9 / 10 : ℝ))) * (16 * n) := by gcongr
      _ = 16 * n * Real.log X * X ^ (-(9 / 10 : ℝ)) := by ring
  · intro p hp
    have e : ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D),
        (if D ∈ auxRange X then 1 / N else 0) =
        (((auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D)).card : ℝ) / N := by
      rw [Finset.sum_congr rfl (fun D hD => ite_eq_left (Finset.mem_filter.1 hD).1),
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]
    have hc := card_aux_filter_dvd hX0 (m := (p : ℤ)) (by exact_mod_cast hp.pos)
    have hc' := (abs_le.1 hc).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e2 : 2 * auxK X / ((p : ℤ) : ℝ) = N / p := by rw [hN]; push_cast; ring
    rw [e2] at hc'
    have : (((auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D)).card : ℝ) / N ≤ 1 / p + 2 / N := by
      rw [div_le_iff₀ hNpos]
      have : (1 / (p : ℝ) + 2 / N) * N = N / p + 2 := by field_simp
      rw [this]
      linarith
    have h2N : 2 / N ≤ 2 / X := by gcongr
    have h2X : 2 / X ≤ 16 * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
      have : 2 / X = 2 * (1 / X) := by ring
      rw [this]
      have h0 : 0 ≤ Real.log X * X ^ (-(9 / 10 : ℝ)) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)
        positivity
      nlinarith
    linarith
  · intro E hE
    have himg : E.image (Sample.disc σ).toAux = E := by
      have : (Sample.disc σ).toAux = id := by funext D; rfl
      rw [this, Finset.image_id]
    rw [himg]
    have hsub : E ⊆ auxRange X := hE.trans (points_disc_subset_auxRange σ X)
    rw [Finset.sum_congr rfl (fun D hD => ite_eq_left (hsub hD)), Finset.sum_const, nsmul_eq_mul]
    have hP := card_points_disc_ge σ hX
    have hPpos : 0 < (((Sample.disc σ).points X).card : ℝ) := by linarith
    rw [div_le_iff₀ hPpos]
    have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    have : N ≤ 64 * (((Sample.disc σ).points X).card : ℝ) := by linarith
    calc (E.card : ℝ) = (E.card : ℝ) * (1 / N) * N := by field_simp
      _ ≤ (E.card : ℝ) * (1 / N) * (64 * (((Sample.disc σ).points X).card : ℝ)) := by gcongr
      _ = 64 * ((E.card : ℝ) * (1 / N)) * (((Sample.disc σ).points X).card : ℝ) := by ring

/-! ## Quadratic forms of divisor sums -/

lemma sum_sq_expand (T : Finset ℤ) (S : Finset ℕ) (α : ℕ → ℝ) (g : ℤ → ℝ) :
    ∑ D ∈ T, (∑ b ∈ S.filter (fun b : ℕ => (b : ℤ) ∣ D), α b) ^ 2 * g D =
      ∑ b ∈ S, ∑ c ∈ S, α b * α c *
        ∑ D ∈ T.filter (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D), g D := by
  have hl : ∀ (b c : ℕ) (D : ℤ), ((Nat.lcm b c : ℕ) : ℤ) ∣ D ↔ ((b : ℤ) ∣ D ∧ (c : ℤ) ∣ D) := by
    intro b c D
    simp only [Int.natCast_dvd]
    exact Nat.lcm_dvd_iff
  simp_rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  refine Finset.sum_congr rfl (fun D _ => ?_)
  by_cases hb : (b : ℤ) ∣ D <;> by_cases hc : (c : ℤ) ∣ D <;> simp [hb, hc, hl]

lemma gcd_eq_sum_totient (Z : ℕ) {b c : ℕ} (hb : b ∈ Icc 1 Z) (_hc : c ∈ Icc 1 Z) :
    (Nat.gcd b c : ℝ) = ∑ r ∈ Icc 1 Z, if r ∣ b ∧ r ∣ c then (φ r : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  rw [mem_Icc] at hb
  have : (Icc 1 Z).filter (fun r => r ∣ b ∧ r ∣ c) = (Nat.gcd b c).divisors := by
    ext r
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, (Nat.gcd_pos_of_pos_left _ (by omega)).ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (by omega), (Nat.le_of_dvd (by omega) h.1).trans hb.2⟩, h⟩
  rw [this]
  exact_mod_cast (Nat.sum_totient _).symm

/-- Diagonalisation: `∑ α_b α_c / [b,c] = ∑_r φ(r) (∑_{r ∣ b} α_b / b)²`. -/
lemma diag (Z : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 Z) (α : ℕ → ℝ) :
    ∑ b ∈ S, ∑ c ∈ S, α b * α c / (Nat.lcm b c : ℝ) =
      ∑ r ∈ Icc 1 Z, (φ r : ℝ) * (∑ b ∈ S.filter (r ∣ ·), α b / b) ^ 2 := by
  have h1 : ∀ b ∈ S, ∀ c ∈ S, α b * α c / (Nat.lcm b c : ℝ) =
      ∑ r ∈ Icc 1 Z, if r ∣ b ∧ r ∣ c then (φ r : ℝ) * (α b / b) * (α c / c) else 0 := by
    intro b hb c hc
    have hb1 := (mem_Icc.1 (hS hb)).1
    have hc1 := (mem_Icc.1 (hS hc)).1
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hgl : (Nat.gcd b c : ℝ) * (Nat.lcm b c : ℝ) = b * c := by exact_mod_cast Nat.gcd_mul_lcm b c
    have hl0 : (Nat.lcm b c : ℝ) ≠ 0 := by
      have : 0 < Nat.lcm b c := Nat.lcm_pos (by omega) (by omega)
      positivity
    have e : α b * α c / (Nat.lcm b c : ℝ) = (α b / b) * (α c / c) * (Nat.gcd b c : ℝ) := by
      rw [div_eq_iff hl0, mul_assoc, hgl]
      field_simp
    rw [e, gcd_eq_sum_totient Z (hS hb) (hS hc), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs <;> ring
  calc ∑ b ∈ S, ∑ c ∈ S, α b * α c / (Nat.lcm b c : ℝ)
      = ∑ b ∈ S, ∑ c ∈ S, ∑ r ∈ Icc 1 Z,
          (if r ∣ b ∧ r ∣ c then (φ r : ℝ) * (α b / b) * (α c / c) else 0) :=
        by
          refine Finset.sum_congr rfl (fun b hb => ?_)
          refine Finset.sum_congr rfl (fun c hc => ?_)
          exact h1 b hb c hc
    _ = _ := ?_
  simp_rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hb : r ∣ b <;> by_cases hc : r ∣ c <;> simp [hb, hc, mul_assoc]

/-- The error of replacing counts by their main terms in a quadratic form. -/
lemma quad_error (S : Finset ℕ) (α : ℕ → ℝ) (h m : ℕ → ℕ → ℝ) (M E : ℝ)
    (hh : ∀ b ∈ S, ∀ c ∈ S, |h b c - M / m b c| ≤ E) :
    |∑ b ∈ S, ∑ c ∈ S, α b * α c * h b c - M * ∑ b ∈ S, ∑ c ∈ S, α b * α c / m b c| ≤
      E * (∑ b ∈ S, |α b|) ^ 2 := by
  have e : ∑ b ∈ S, ∑ c ∈ S, α b * α c * h b c - M * ∑ b ∈ S, ∑ c ∈ S, α b * α c / m b c =
      ∑ b ∈ S, ∑ c ∈ S, α b * α c * (h b c - M / m b c) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    ring
  rw [e, sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b hb => ?_))
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun c hc => ?_))
  rw [abs_mul, abs_mul]
  have := hh b hb c hc
  have h0 : 0 ≤ |α b| * |α c| := by positivity
  nlinarith

/-! ## Selberg's weights at level `Z` -/

/-- `G = ∑_{s ≤ Z} μ²(s)/φ(s)`. -/
noncomputable def selG (Z : ℕ) : ℝ := ∑ s ∈ Icc 1 Z, ((μ s : ℤ) : ℝ) ^ 2 / (φ s : ℝ)

/-- `y_s = μ(s)/(G φ(s))` for `1 ≤ s ≤ Z`, and `0` otherwise. -/
noncomputable def selY (Z s : ℕ) : ℝ :=
  if s ∈ Icc 1 Z then ((μ s : ℤ) : ℝ) / (selG Z * φ s) else 0

/-- `ℓ_b = b ∑_{b ∣ s ≤ Z} μ(s/b) y_s`. -/
noncomputable def selL (Z b : ℕ) : ℝ :=
  b * ∑ s ∈ (Icc 1 Z).filter (b ∣ ·), ((μ (s / b) : ℤ) : ℝ) * selY Z s

/-- The weight `W(D) = (∑_{b ∣ D, b ≤ Z} ℓ_b)²`. -/
noncomputable def selW (Z : ℕ) (D : ℤ) : ℝ :=
  (∑ b ∈ (Icc 1 Z).filter (fun b : ℕ => (b : ℤ) ∣ D), selL Z b) ^ 2

lemma moebius_sq_real (s : ℕ) : ((μ s : ℤ) : ℝ) ^ 2 = |((μ s : ℤ) : ℝ)| := by
  rw [← Int.cast_pow, ← Int.cast_abs, ArithmeticFunction.moebius_sq, ArithmeticFunction.abs_moebius]

lemma one_le_selG {Z : ℕ} (hZ : 1 ≤ Z) : 1 ≤ selG Z := by
  unfold selG
  have h1 : (1 : ℕ) ∈ Icc 1 Z := mem_Icc.2 ⟨le_rfl, hZ⟩
  have := Finset.single_le_sum (f := fun s : ℕ => ((μ s : ℤ) : ℝ) ^ 2 / (φ s : ℝ))
    (fun s _ => by positivity) h1
  simpa using this

lemma selY_of_not_squarefree {Z s : ℕ} (hs : ¬ Squarefree s) : selY Z s = 0 := by
  unfold selY
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  simp

lemma sum_abs_selY {Z : ℕ} (hZ : 1 ≤ Z) : ∑ s ∈ Icc 1 Z, |selY Z s| = 1 := by
  have hG := one_le_selG hZ
  have e : ∀ s ∈ Icc 1 Z, |selY Z s| = ((μ s : ℤ) : ℝ) ^ 2 / (φ s : ℝ) / selG Z := by
    intro s hs
    have hφ : (0 : ℝ) < φ s := by exact_mod_cast Nat.totient_pos.2 (mem_Icc.1 hs).1
    have hGφ : 0 < selG Z * φ s := mul_pos (by linarith) hφ
    unfold selY
    rw [ite_eq_left hs, abs_div, abs_of_pos hGφ, ← moebius_sq_real]
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  unfold selG
  exact div_self (by unfold selG at hG; linarith)

lemma selL_of_gt {Z b : ℕ} (hb : Z < b) : selL Z b = 0 := by
  unfold selL
  rw [Finset.sum_eq_zero, mul_zero]
  intro s hs
  rw [mem_filter, mem_Icc] at hs
  exact absurd ((Nat.le_of_dvd (by omega) hs.2).trans hs.1.2) (by omega)

lemma selL_of_not_squarefree {Z b : ℕ} (hb : ¬ Squarefree b) : selL Z b = 0 := by
  unfold selL
  rw [Finset.sum_eq_zero, mul_zero]
  intro s hs
  rw [mem_filter] at hs
  rw [selY_of_not_squarefree (fun h => hb (h.squarefree_of_dvd hs.2)), mul_zero]

lemma selL_one {Z : ℕ} (hZ : 1 ≤ Z) : selL Z 1 = 1 := by
  have hG := one_le_selG hZ
  unfold selL
  rw [Finset.filter_true_of_mem (fun s _ => one_dvd s), Nat.cast_one, one_mul]
  have e : ∀ s ∈ Icc 1 Z, ((μ (s / 1) : ℤ) : ℝ) * selY Z s =
      ((μ s : ℤ) : ℝ) ^ 2 / (φ s : ℝ) / selG Z := by
    intro s hs
    have hφ : (0 : ℝ) < φ s := by exact_mod_cast Nat.totient_pos.2 (mem_Icc.1 hs).1
    unfold selY
    rw [ite_eq_left hs, Nat.div_one]
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  exact div_self (by unfold selG at hG; linarith)

lemma abs_selL_le {Z : ℕ} (hZ : 1 ≤ Z) (b : ℕ) : |selL Z b| ≤ b := by
  unfold selL
  rw [abs_mul, Nat.abs_cast]
  have h : |∑ s ∈ (Icc 1 Z).filter (b ∣ ·), ((μ (s / b) : ℤ) : ℝ) * selY Z s| ≤ 1 := by
    calc _ ≤ ∑ s ∈ (Icc 1 Z).filter (b ∣ ·), |((μ (s / b) : ℤ) : ℝ) * selY Z s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ (Icc 1 Z).filter (b ∣ ·), |selY Z s| := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          rw [abs_mul]
          have : |((μ (s / b) : ℤ) : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          nlinarith [abs_nonneg (selY Z s)]
      _ ≤ ∑ s ∈ Icc 1 Z, |selY Z s| :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ = 1 := sum_abs_selY hZ
  nlinarith [Nat.cast_nonneg (α := ℝ) b]

lemma abs_selL_le_Z {Z : ℕ} (hZ : 1 ≤ Z) (b : ℕ) : |selL Z b| ≤ Z := by
  rcases le_or_gt b Z with h | h
  · exact (abs_selL_le hZ b).trans (by exact_mod_cast h)
  · rw [selL_of_gt h, abs_zero]; exact Nat.cast_nonneg Z

lemma sum_moebius_div_divisors (t : ℕ) :
    ∑ c ∈ t.divisors, ((μ (t / c) : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors t (fun c => ((μ c : ℤ) : ℝ))]
  have := congrArg (fun f : ArithmeticFunction ℤ => f t) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at this
  rw [← Int.cast_sum, this]
  split_ifs <;> simp

lemma sum_moebius_between {Z r s : ℕ} (hr : 1 ≤ r) (hs : s ∈ Icc 1 Z) :
    ∑ b ∈ (Icc 1 Z).filter (fun b => r ∣ b ∧ b ∣ s), ((μ (s / b) : ℤ) : ℝ) =
      if s = r then 1 else 0 := by
  rw [mem_Icc] at hs
  by_cases hrs : r ∣ s
  · obtain ⟨t, rfl⟩ := hrs
    have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [show (∑ b ∈ (Icc 1 Z).filter (fun b => r ∣ b ∧ b ∣ r * t), ((μ (r * t / b) : ℤ) : ℝ)) =
        ∑ c ∈ t.divisors, ((μ (t / c) : ℤ) : ℝ) from ?_, sum_moebius_div_divisors]
    · have : r * t = r ↔ t = 1 := by
        constructor
        · intro h; exact (Nat.mul_eq_left (by omega)).1 h
        · rintro rfl; ring
      simp only [this]
    refine Finset.sum_nbij' (fun b => b / r) (fun c => r * c) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [mem_filter] at hb
      obtain ⟨_, ⟨c, rfl⟩, hbs⟩ := hb
      rw [Nat.mul_div_cancel_left _ (by omega), Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mul_dvd_mul_left (by omega) hbs, ht.ne'⟩
    · intro c hc
      rw [Nat.mem_divisors] at hc
      rw [mem_filter, mem_Icc]
      have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc.1 ht
      refine ⟨⟨Nat.mul_pos (by omega) hc0, (Nat.mul_le_mul_left r (Nat.le_of_dvd ht hc.1)).trans hs.2⟩,
        dvd_mul_right r c, Nat.mul_dvd_mul_left r hc.1⟩
    · intro b hb
      rw [mem_filter] at hb
      exact Nat.mul_div_cancel' hb.2.1
    · intro c _
      exact Nat.mul_div_cancel_left _ (by omega)
    · intro b hb
      rw [mem_filter] at hb
      obtain ⟨_, ⟨c, rfl⟩, _⟩ := hb
      rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_mul_left _ _ (by omega)]
  · rw [Finset.filter_false_of_mem, Finset.sum_empty]
    · rw [ite_eq_right]; rintro rfl; exact hrs dvd_rfl
    · rintro b - ⟨h1, h2⟩; exact hrs (h1.trans h2)

/-- Möbius inversion: `∑_{r ∣ b ≤ Z} ℓ_b / b = y_r`. -/
lemma sum_selL_div {Z r : ℕ} (hr : 1 ≤ r) :
    ∑ b ∈ (Icc 1 Z).filter (r ∣ ·), selL Z b / b = selY Z r := by
  have e1 : ∀ b ∈ (Icc 1 Z).filter (r ∣ ·), selL Z b / b =
      ∑ s ∈ Icc 1 Z, if b ∣ s then ((μ (s / b) : ℤ) : ℝ) * selY Z s else 0 := by
    intro b hb
    have hb0 : (b : ℝ) ≠ 0 := by
      have := (mem_Icc.1 (mem_filter.1 hb).1).1; positivity
    unfold selL
    rw [← Finset.sum_filter]
    field_simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ s ∈ Icc 1 Z, (∑ b ∈ (Icc 1 Z).filter (r ∣ ·),
      if b ∣ s then ((μ (s / b) : ℤ) : ℝ) * selY Z s else 0) =
      selY Z s * if s = r then 1 else 0 := by
    intro s hs
    rw [← sum_moebius_between hr hs, Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
    exact Finset.sum_congr rfl (fun b _ => mul_comm _ _)
  rw [Finset.sum_congr rfl e2]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · unfold selY; rw [ite_eq_right h]

/-! ## The quadratic forms -/

lemma selQ_eq {Z : ℕ} (hZ : 1 ≤ Z) :
    ∑ b ∈ Icc 1 Z, ∑ c ∈ Icc 1 Z, selL Z b * selL Z c / (Nat.lcm b c : ℝ) = 1 / selG Z := by
  have hG := one_le_selG hZ
  rw [diag Z (Icc 1 Z) subset_rfl]
  have e : ∀ r ∈ Icc 1 Z, (φ r : ℝ) * (∑ b ∈ (Icc 1 Z).filter (r ∣ ·), selL Z b / b) ^ 2 =
      ((μ r : ℤ) : ℝ) ^ 2 / (φ r : ℝ) / selG Z ^ 2 := by
    intro r hr
    have hφ : (0 : ℝ) < φ r := by exact_mod_cast Nat.totient_pos.2 (mem_Icc.1 hr).1
    rw [sum_selL_div (mem_Icc.1 hr).1]
    unfold selY
    rw [ite_eq_left hr]
    field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  change selG Z / selG Z ^ 2 = 1 / selG Z
  field_simp

/-- `u_b = ℓ_b + ℓ_{pb}`, the combined weight on `p ∣ D`. -/
noncomputable def selU (Z p b : ℕ) : ℝ := selL Z b + selL Z (p * b)

lemma pb_mem_of_selL_ne {Z p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b) (h : selL Z (p * b) ≠ 0) :
    p * b ∈ Icc 1 Z := by
  refine mem_Icc.2 ⟨Nat.mul_pos hp.pos hb, ?_⟩
  by_contra h'
  exact h (selL_of_gt (by omega))

lemma sum_selL_dvd_eq_sum_selU {Z p : ℕ} (hp : p.Prime) {D : ℤ} (hpD : (p : ℤ) ∣ D) :
    ∑ b ∈ (Icc 1 Z).filter (fun b : ℕ => (b : ℤ) ∣ D), selL Z b =
      ∑ b ∈ ((Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b)).filter (fun b : ℕ => (b : ℤ) ∣ D),
        selU Z p b := by
  set G := ((Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b)).filter (fun b : ℕ => (b : ℤ) ∣ D)
  unfold selU
  rw [Finset.sum_add_distrib,
    ← Finset.sum_filter_add_sum_filter_not ((Icc 1 Z).filter (fun b : ℕ => (b : ℤ) ∣ D))
      (fun b : ℕ => ¬ p ∣ b)]
  have hG : ((Icc 1 Z).filter (fun b : ℕ => (b : ℤ) ∣ D)).filter (fun b : ℕ => ¬ p ∣ b) = G := by
    ext b; simp only [G, mem_filter]; tauto
  rw [hG]
  congr 1
  symm
  refine Finset.sum_bij_ne_zero (fun b _ _ => p * b) ?_ ?_ ?_ ?_
  · intro b hb h
    simp only [G, mem_filter] at hb
    simp only [mem_filter, not_not]
    have hb1 := (mem_Icc.1 hb.1.1).1
    refine ⟨⟨pb_mem_of_selL_ne hp hb1 h, ?_⟩, dvd_mul_right p b⟩
    rw [Int.natCast_dvd] at hpD hb ⊢
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd ((hp.coprime_iff_not_dvd).2 hb.1.2) hpD hb.2
  · intro b₁ _ _ b₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro b' hb' h
    simp only [mem_filter, not_not] at hb'
    obtain ⟨⟨hb'I, hb'D⟩, ⟨b, rfl⟩⟩ := hb'
    have hsq : Squarefree (p * b) := by
      by_contra hs; exact h (selL_of_not_squarefree hs)
    have hcop := (Nat.squarefree_mul_iff.1 hsq).1
    have hpb : ¬ p ∣ b := fun hd => by
      have := Nat.Coprime.eq_one_of_dvd hcop hd
      exact hp.one_lt.ne' this
    have hbI := mem_Icc.1 hb'I
    have hb1 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hbI
      · exact h0
    refine ⟨b, ?_, h, rfl⟩
    simp only [G, mem_filter]
    refine ⟨⟨mem_Icc.2 ⟨hb1, ?_⟩, hpb⟩, ?_⟩
    · exact (Nat.le_mul_of_pos_left b hp.pos).trans hbI.2
    · exact (Int.natCast_dvd_natCast.2 (dvd_mul_left b p)).trans hb'D
  · intro b _ _; rfl

lemma sq_sum_selU_div_le {Z p r : ℕ} (hZ : 1 ≤ Z) (hp : p.Prime) (hr : 1 ≤ r) :
    (∑ b ∈ ((Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b)).filter (r ∣ ·), selU Z p b / b) ^ 2 ≤
      (selY Z r) ^ 2 := by
  by_cases hpr : p ∣ r
  · rw [Finset.filter_false_of_mem, Finset.sum_empty]
    · simpa using sq_nonneg (selY Z r)
    · intro b hb hrb
      exact (mem_filter.1 hb).2 (hpr.trans hrb)
  have hG := one_le_selG hZ
  have hcop : Nat.Coprime p r := (hp.coprime_iff_not_dvd).2 hpr
  set Gr := ((Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b)).filter (r ∣ ·)
  -- first part: `y_r - y_{pr}`
  have h1 : ∑ b ∈ Gr, selL Z b / b = selY Z r - selY Z (p * r) := by
    have := Finset.sum_filter_add_sum_filter_not ((Icc 1 Z).filter (r ∣ ·)) (fun b : ℕ => p ∣ b)
      (fun b => selL Z b / b)
    rw [sum_selL_div hr] at this
    have e1 : ((Icc 1 Z).filter (r ∣ ·)).filter (fun b : ℕ => p ∣ b) =
        (Icc 1 Z).filter (p * r ∣ ·) := by
      ext b
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨h, hrb⟩, hpb⟩; exact ⟨h, hcop.mul_dvd_of_dvd_of_dvd hpb hrb⟩
      · rintro ⟨h, hd⟩
        exact ⟨⟨h, (dvd_mul_left r p).trans hd⟩, (dvd_mul_right p r).trans hd⟩
    have e2 : ((Icc 1 Z).filter (r ∣ ·)).filter (fun b : ℕ => ¬ p ∣ b) = Gr := by
      ext b; simp only [Gr, mem_filter]; tauto
    rw [e1, e2, sum_selL_div (Nat.mul_pos hp.pos hr)] at this
    linarith
  -- second part: `p y_{pr}`
  have h2 : ∑ b ∈ Gr, selL Z (p * b) / b = p * selY Z (p * r) := by
    have e : ∀ b ∈ Gr, selL Z (p * b) / b = p * (selL Z (p * b) / ((p * b : ℕ) : ℝ)) := by
      intro b hb
      have hb1 := (mem_Icc.1 (mem_filter.1 (mem_filter.1 hb).1).1).1
      have : (b : ℝ) ≠ 0 := by positivity
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast
      field_simp
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← sum_selL_div (Z := Z) (Nat.mul_pos hp.pos hr)]
    congr 1
    refine Finset.sum_bij_ne_zero (fun b _ _ => p * b) ?_ ?_ ?_ ?_
    · intro b hb h
      simp only [Gr, mem_filter] at hb
      have hb1 := (mem_Icc.1 hb.1.1).1
      have h' : selL Z (p * b) ≠ 0 := fun h0 => h (by rw [h0, zero_div])
      exact mem_filter.2 ⟨pb_mem_of_selL_ne hp hb1 h', Nat.mul_dvd_mul_left p hb.2⟩
    · intro b₁ _ _ b₂ _ _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro b' hb' h
      rw [mem_filter] at hb'
      obtain ⟨hb'I, ⟨k, rfl⟩⟩ := hb'
      have h' : selL Z (p * r * k) ≠ 0 := fun h0 => h (by rw [h0, zero_div])
      have hsq : Squarefree (p * (r * k)) := by
        rw [← mul_assoc]; by_contra hs; exact h' (selL_of_not_squarefree hs)
      have hcop' := (Nat.squarefree_mul_iff.1 hsq).1
      have hpb : ¬ p ∣ r * k := fun hd => hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop' hd)
      have hbI := mem_Icc.1 hb'I
      have hk1 : 1 ≤ r * k := by
        rcases Nat.eq_zero_or_pos (r * k) with h0 | h0
        · rw [mul_assoc, h0] at hbI; simp at hbI
        · exact h0
      refine ⟨r * k, ?_, ?_, by ring⟩
      · simp only [Gr, mem_filter]
        refine ⟨⟨mem_Icc.2 ⟨hk1, ?_⟩, hpb⟩, dvd_mul_right r k⟩
        rw [mul_assoc] at hbI
        exact (Nat.le_mul_of_pos_left _ hp.pos).trans hbI.2
      · rw [← mul_assoc]; exact h
    · intro b _ _; rfl
  have hV : ∑ b ∈ Gr, selU Z p b / b = selY Z r + ((p : ℝ) - 1) * selY Z (p * r) := by
    unfold selU
    simp_rw [add_div]
    rw [Finset.sum_add_distrib, h1, h2]
    ring
  rw [hV]
  by_cases hprI : p * r ∈ Icc 1 Z
  · have hrI : r ∈ Icc 1 Z := mem_Icc.2 ⟨hr, (Nat.le_mul_of_pos_left r hp.pos).trans
      (mem_Icc.1 hprI).2⟩
    have hφ : (0 : ℝ) < φ r := by exact_mod_cast Nat.totient_pos.2 hr
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have := hp.two_le; have : (2 : ℝ) ≤ p := by exact_mod_cast this
      linarith
    have hμ : ((μ (p * r) : ℤ) : ℝ) = - ((μ r : ℤ) : ℝ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    have hφpr : ((φ (p * r) : ℕ) : ℝ) = ((p : ℝ) - 1) * φ r := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_pred hp.pos]
    have : selY Z r + ((p : ℝ) - 1) * selY Z (p * r) = 0 := by
      unfold selY
      rw [ite_eq_left hrI, ite_eq_left hprI, hμ, hφpr]
      field_simp
      ring
    rw [this]
    simpa using sq_nonneg (selY Z r)
  · unfold selY
    rw [ite_eq_right hprI, mul_zero, add_zero]

lemma selQp_le {Z p : ℕ} (hZ : 1 ≤ Z) (hp : p.Prime) :
    ∑ b ∈ (Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b), ∑ c ∈ (Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b),
      selU Z p b * selU Z p c / (Nat.lcm b c : ℝ) ≤ 1 / selG Z := by
  rw [diag Z _ (filter_subset _ _), ← selQ_eq hZ, diag Z (Icc 1 Z) subset_rfl]
  refine Finset.sum_le_sum (fun r hr => ?_)
  have hφ : (0 : ℝ) ≤ φ r := Nat.cast_nonneg _
  rw [sum_selL_div (mem_Icc.1 hr).1]
  exact mul_le_mul_of_nonneg_left (sq_sum_selU_div_le hZ hp (mem_Icc.1 hr).1) hφ

/-! ## The lower bound `G ≥ ½ log (Z + 1)` -/

lemma sum_inv_sq_le_two (Z : ℕ) : ∑ m ∈ Icc 1 Z, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  have key : ∀ Z : ℕ, ∑ m ∈ Icc 1 (Z + 1), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / ((Z : ℝ) + 1) := by
    intro Z
    induction Z with
    | zero => norm_num
    | succ Z ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hZ : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
      have k : (1 : ℝ) / (((Z + 1 + 1 : ℕ) : ℝ) ^ 2) ≤
          1 / ((Z : ℝ) + 1) - 1 / (((Z + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at k ⊢
      linarith
  rcases Nat.eq_zero_or_pos Z with rfl | hZ
  · simp
  · obtain ⟨Z', rfl⟩ := Nat.exists_eq_add_of_le hZ
    rw [add_comm]
    have := key Z'
    have : (0 : ℝ) ≤ 1 / ((Z' : ℝ) + 1) := by positivity
    linarith

lemma log_le_two_mul_selG (Z : ℕ) : Real.log ((Z : ℝ) + 1) ≤ 2 * selG Z := by
  have hH : Real.log ((Z : ℝ) + 1) ≤ ∑ n ∈ Icc 1 Z, (1 : ℝ) / n := by
    have := log_add_one_le_harmonic Z
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  -- `n = e² d` with `d` squarefree
  have hdec : ∀ n : ℕ, ∃ ed : ℕ × ℕ, ed.1 ^ 2 * ed.2 = n ∧ Squarefree ed.2 := by
    intro n
    obtain ⟨e, d, h1, h2⟩ := exists_sq_mul_squarefree n
    exact ⟨(e, d), h1, h2⟩
  choose g hg using hdec
  set A := (Icc 1 Z).filter Squarefree
  have hsub : (Icc 1 Z).image (fun n => ((g n).2, (g n).1)) ⊆ A ×ˢ Icc 1 Z := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := hg n
    have hn' := mem_Icc.1 hn
    have he : 1 ≤ (g n).1 := by
      rcases Nat.eq_zero_or_pos (g n).1 with h0 | h0
      · rw [h0] at h1; simp at h1; omega
      · exact h0
    have hd : 1 ≤ (g n).2 := by
      rcases Nat.eq_zero_or_pos (g n).2 with h0 | h0
      · rw [h0] at h1; simp at h1; omega
      · exact h0
    have hdn : (g n).2 ≤ n := by
      calc (g n).2 ≤ (g n).1 ^ 2 * (g n).2 := Nat.le_mul_of_pos_left _ (pow_pos he 2)
        _ = n := h1
    have hen : (g n).1 ≤ n := by
      calc (g n).1 ≤ (g n).1 ^ 2 := by nlinarith
        _ ≤ (g n).1 ^ 2 * (g n).2 := Nat.le_mul_of_pos_right _ hd
        _ = n := h1
    rw [mem_product, mem_filter, mem_Icc, mem_Icc]
    exact ⟨⟨⟨hd, hdn.trans hn'.2⟩, h2⟩, he, hen.trans hn'.2⟩
  have hinj : Set.InjOn (fun n => ((g n).2, (g n).1)) (Icc 1 Z : Set ℕ) := by
    intro n₁ _ n₂ _ h
    simp only [Prod.mk.injEq] at h
    rw [← (hg n₁).1, ← (hg n₂).1, h.1, h.2]
  have h1 : ∑ n ∈ Icc 1 Z, (1 : ℝ) / n ≤
      (∑ d ∈ A, (1 : ℝ) / d) * ∑ e ∈ Icc 1 Z, (1 : ℝ) / ((e : ℝ) ^ 2) := by
    have e1 : ∑ n ∈ Icc 1 Z, (1 : ℝ) / n =
        ∑ x ∈ (Icc 1 Z).image (fun n => ((g n).2, (g n).1)), (1 : ℝ) / (x.1 * x.2 ^ 2) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have : (n : ℝ) = ((g n).1 : ℝ) ^ 2 * (g n).2 := by exact_mod_cast (hg n).1.symm
      rw [this]
      ring
    rw [e1, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity) |>.trans ?_
    refine le_of_eq (Finset.sum_congr rfl (fun x _ => ?_))
    rw [one_div_mul_one_div]
  have h2 := sum_inv_sq_le_two Z
  have h3 : ∑ d ∈ A, (1 : ℝ) / d ≤ selG Z := by
    unfold selG
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hd1 := (mem_Icc.1 hd).1
    have hφ : (0 : ℝ) < φ d := by exact_mod_cast Nat.totient_pos.2 hd1
    split_ifs with hsq
    · rw [moebius_sq_real, ← Int.cast_abs, ArithmeticFunction.abs_moebius, ite_eq_left hsq]
      push_cast
      exact one_div_le_one_div_of_le hφ (by exact_mod_cast Nat.totient_le d)
    · positivity
  have h0 : 0 ≤ ∑ d ∈ A, (1 : ℝ) / d := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

/-! ## The sieve weight on `auxRange X` -/

lemma sum_abs_selL_le {Z : ℕ} (hZ : 1 ≤ Z) : ∑ b ∈ Icc 1 Z, |selL Z b| ≤ (Z : ℝ) ^ 2 := by
  calc ∑ b ∈ Icc 1 Z, |selL Z b| ≤ ∑ b ∈ Icc 1 Z, (Z : ℝ) :=
        Finset.sum_le_sum (fun b _ => abs_selL_le_Z hZ b)
    _ = (Z : ℝ) ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

lemma sum_abs_selU_le {Z p : ℕ} (hZ : 1 ≤ Z) :
    ∑ b ∈ (Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b), |selU Z p b| ≤ 2 * (Z : ℝ) ^ 2 := by
  calc ∑ b ∈ (Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b), |selU Z p b|
      ≤ ∑ b ∈ Icc 1 Z, |selU Z p b| :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ b ∈ Icc 1 Z, (2 * (Z : ℝ)) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        unfold selU
        have h1 := abs_selL_le_Z hZ b
        have h2 := abs_selL_le_Z hZ (p * b)
        calc |selL Z b + selL Z (p * b)| ≤ |selL Z b| + |selL Z (p * b)| := abs_add_le _ _
          _ ≤ 2 * (Z : ℝ) := by linarith
    _ = 2 * (Z : ℝ) ^ 2 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring

lemma lcm_pos_int {Z b c : ℕ} (hb : b ∈ Icc 1 Z) (hc : c ∈ Icc 1 Z) :
    (0 : ℤ) < ((Nat.lcm b c : ℕ) : ℤ) := by
  have := Nat.lcm_pos (mem_Icc.1 hb).1 (mem_Icc.1 hc).1
  exact_mod_cast this

/-- `S_W = 2K/G + O(Z⁴)`. -/
lemma sum_selW_approx {X : ℝ} (hX : 0 ≤ X) {Z : ℕ} (hZ : 1 ≤ Z) :
    |∑ D ∈ auxRange X, selW Z D - 2 * auxK X * (1 / selG Z)| ≤ 2 * (Z : ℝ) ^ 4 := by
  have e : ∑ D ∈ auxRange X, selW Z D = ∑ b ∈ Icc 1 Z, ∑ c ∈ Icc 1 Z, selL Z b * selL Z c *
      ((((auxRange X).filter (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D)).card : ℕ) : ℝ) := by
    have := sum_sq_expand (auxRange X) (Icc 1 Z) (selL Z) (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
    unfold selW
    rw [this]
  rw [e, ← selQ_eq hZ]
  have := quad_error (Icc 1 Z) (selL Z)
    (fun b c => ((((auxRange X).filter (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D)).card : ℕ) : ℝ))
    (fun b c => (Nat.lcm b c : ℝ)) (2 * auxK X) 2 (by
      intro b hb c hc
      have := card_aux_filter_dvd hX (lcm_pos_int hb hc)
      simpa using this)
  refine this.trans ?_
  have h := sum_abs_selL_le hZ
  have h0 : 0 ≤ ∑ b ∈ Icc 1 Z, |selL Z b| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc 2 * (∑ b ∈ Icc 1 Z, |selL Z b|) ^ 2 ≤ 2 * ((Z : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 2 * (Z : ℝ) ^ 4 := by ring

lemma abs_sum_selW_kronecker_le {X : ℝ} (hX : 0 ≤ X) {Z : ℕ} (hZ : 1 ≤ Z) {n : ℕ}
    (hn : n ≠ 0) (hsq : ¬ IsSquare n) :
    |∑ D ∈ auxRange X, selW Z D * (kronecker D n : ℝ)| ≤ 16 * n * (Z : ℝ) ^ 4 := by
  have e := sum_sq_expand (auxRange X) (Icc 1 Z) (selL Z) (fun D => (kronecker D n : ℝ))
  unfold selW
  rw [e]
  have := quad_error (Icc 1 Z) (selL Z)
    (fun b c => ∑ D ∈ (auxRange X).filter (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D),
      (kronecker D n : ℝ))
    (fun b c => (Nat.lcm b c : ℝ)) 0 (16 * n) (by
      intro b hb c hc
      simpa using abs_sum_aux_kronecker_le hX hn hsq (lcm_pos_int hb hc))
  simp only [zero_mul, sub_zero] at this
  refine this.trans ?_
  have h := sum_abs_selL_le hZ
  have h0 : 0 ≤ ∑ b ∈ Icc 1 Z, |selL Z b| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  calc 16 * (n : ℝ) * (∑ b ∈ Icc 1 Z, |selL Z b|) ^ 2 ≤ 16 * n * ((Z : ℝ) ^ 2) ^ 2 := by gcongr
    _ = 16 * n * (Z : ℝ) ^ 4 := by ring

lemma sum_selW_dvd_le {X : ℝ} (hX : 0 ≤ X) {Z : ℕ} (hZ : 1 ≤ Z) {p : ℕ} (hp : p.Prime) :
    ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), selW Z D ≤
      (∑ D ∈ auxRange X, selW Z D) / p + 10 * (Z : ℝ) ^ 4 := by
  set Sp := (Icc 1 Z).filter (fun b : ℕ => ¬ p ∣ b)
  have hG := one_le_selG hZ
  have hK : 0 ≤ auxK X := by
    unfold auxK
    have : ⌊X⌋ ≤ ⌊2 * X⌋ := Int.floor_mono (by linarith)
    exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊2 * X⌋ - ⌊X⌋)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  -- rewrite the weight on multiples of `p`
  have e1 : ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), selW Z D =
      ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D),
        (∑ b ∈ Sp.filter (fun b : ℕ => (b : ℤ) ∣ D), selU Z p b) ^ 2 * 1 := by
    refine Finset.sum_congr rfl (fun D hD => ?_)
    unfold selW
    rw [sum_selL_dvd_eq_sum_selU hp (mem_filter.1 hD).2, mul_one]
  rw [e1, sum_sq_expand]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : ∀ b ∈ Sp, ∀ c ∈ Sp,
      ((auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D)).filter
        (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D) =
      (auxRange X).filter (fun D : ℤ => ((p * Nat.lcm b c : ℕ) : ℤ) ∣ D) := by
    intro b hb c hc
    have hpb : Nat.Coprime p b := (hp.coprime_iff_not_dvd).2 (mem_filter.1 hb).2
    have hpc : Nat.Coprime p c := (hp.coprime_iff_not_dvd).2 (mem_filter.1 hc).2
    have hpl : Nat.Coprime p (Nat.lcm b c) :=
      Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul b c) (Nat.Coprime.mul_right hpb hpc)
    rw [Finset.filter_filter]
    refine Finset.filter_congr (fun D _ => ?_)
    simp only [Int.natCast_dvd]
    constructor
    · rintro ⟨h1, h2⟩; exact hpl.mul_dvd_of_dvd_of_dvd h1 h2
    · intro h
      exact ⟨(dvd_mul_right p _).trans h, (dvd_mul_left _ p).trans h⟩
  have hq := quad_error Sp (selU Z p)
    (fun b c => ((((auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D)).filter
        (fun D => ((Nat.lcm b c : ℕ) : ℤ) ∣ D)).card : ℝ))
    (fun b c => ((p * Nat.lcm b c : ℕ) : ℝ)) (2 * auxK X) 2 (by
      intro b hb c hc
      rw [hfilt b hb c hc]
      have hm : (0 : ℤ) < ((p * Nat.lcm b c : ℕ) : ℤ) := by
        have := Nat.lcm_pos (mem_Icc.1 (mem_filter.1 hb).1).1 (mem_Icc.1 (mem_filter.1 hc).1).1
        exact_mod_cast Nat.mul_pos hp.pos this
      simpa using card_aux_filter_dvd hX hm)
  have hmain : ∑ b ∈ Sp, ∑ c ∈ Sp, selU Z p b * selU Z p c / ((p * Nat.lcm b c : ℕ) : ℝ) ≤
      1 / p * (1 / selG Z) := by
    have e : ∑ b ∈ Sp, ∑ c ∈ Sp, selU Z p b * selU Z p c / ((p * Nat.lcm b c : ℕ) : ℝ) =
        1 / p * ∑ b ∈ Sp, ∑ c ∈ Sp, selU Z p b * selU Z p c / (Nat.lcm b c : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      push_cast
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (selQp_le hZ hp) (by positivity)
  have herr : 2 * (∑ b ∈ Sp, |selU Z p b|) ^ 2 ≤ 8 * (Z : ℝ) ^ 4 := by
    have h := sum_abs_selU_le (p := p) hZ
    have h0 : 0 ≤ ∑ b ∈ Sp, |selU Z p b| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc 2 * (∑ b ∈ Sp, |selU Z p b|) ^ 2 ≤ 2 * (2 * (Z : ℝ) ^ 2) ^ 2 := by gcongr
      _ = 8 * (Z : ℝ) ^ 4 := by ring
  have hSW := sum_selW_approx hX hZ
  have hSW' := (abs_le.1 hSW).1
  have hq' := (abs_le.1 hq).2
  have h2K : 2 * auxK X * (1 / p * (1 / selG Z)) ≤
      (∑ D ∈ auxRange X, selW Z D) / p + 2 * (Z : ℝ) ^ 4 := by
    have : 2 * auxK X * (1 / p * (1 / selG Z)) = (2 * auxK X * (1 / selG Z)) / p := by ring
    rw [this]
    have hZ4 : (0 : ℝ) ≤ (Z : ℝ) ^ 4 := by positivity
    have : (2 * auxK X * (1 / selG Z)) / p ≤ ((∑ D ∈ auxRange X, selW Z D) + 2 * (Z : ℝ) ^ 4) / p :=
      div_le_div_of_nonneg_right (by linarith) hp0.le
    refine this.trans ?_
    rw [add_div]
    have : 2 * (Z : ℝ) ^ 4 / p ≤ 2 * (Z : ℝ) ^ 4 := div_le_self (by positivity) hp1
    linarith
  have hmain' : 2 * auxK X * (∑ b ∈ Sp, ∑ c ∈ Sp,
      selU Z p b * selU Z p c / ((p * Nat.lcm b c : ℕ) : ℝ)) ≤
      2 * auxK X * (1 / p * (1 / selG Z)) := mul_le_mul_of_nonneg_left hmain (by linarith)
  linarith

/-! ## The prime samples -/

lemma mem_points_prime_of_nat {M a : ℕ} {hM : 0 < M} {ha : Nat.Coprime a M} {X : ℝ}
    (hX : 0 ≤ X) {p : ℕ} (hp : p.Prime) (hpa : p ≡ a [MOD M]) (h1 : ⌊X⌋₊ < p)
    (h2 : p ≤ ⌊2 * X⌋₊) : (p : ℤ) ∈ (Sample.prime M a hM ha).points X := by
  have h2' : (p : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).1 h2
  simp only [Sample.points, mem_filter, mem_Icc, Int.toNat_natCast, Int.cast_natCast]
  refine ⟨⟨by positivity, Int.le_floor.2 (by push_cast; exact h2')⟩, hp, (Nat.floor_lt hX).1 h1,
    h2', ?_⟩
  have : p % M = a % M := hpa
  exact_mod_cast this

lemma card_primes_le_add_points (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) {X : ℝ}
    (hX : 0 ≤ X) :
    (#{p ∈ Ioc 0 ⌊2 * X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} : ℝ) ≤
      #{p ∈ Ioc 0 ⌊X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} +
        (((Sample.prime M a hM ha).points X).card : ℝ) := by
  have hsub : {p ∈ Ioc 0 ⌊2 * X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} ⊆
      {p ∈ Ioc 0 ⌊X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} ∪
        ((Sample.prime M a hM ha).points X).image Int.toNat := by
    intro p hp
    rw [mem_filter, mem_Ioc] at hp
    rw [mem_union, mem_filter, mem_Ioc, mem_image]
    rcases le_or_gt p ⌊X⌋₊ with h | h
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨p, mem_points_prime_of_nat hX hp.2.1 hp.2.2 h hp.1.2, Int.toNat_natCast p⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := (Sample.prime M a hM ha).points X) (f := Int.toNat)
  exact_mod_cast this.trans (by omega)

/-- The prime number theorem in progressions gives `#points ≥ X / (2 φ(M) log X)`. -/
lemma card_points_prime_ge (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X / (2 * (φ M : ℝ) * Real.log X) ≤ (((Sample.prime M a hM ha).points X).card : ℝ) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hφ : (0 : ℝ) < φ M := by exact_mod_cast Nat.totient_pos.2 hM
  have hδpos : 0 < ((φ M : ℝ))⁻¹ := inv_pos.2 hφ
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := M) ha
  have ht2 := ht.comp (Filter.Tendsto.const_mul_atTop' (two_pos : (0 : ℝ) < 2) Filter.tendsto_id)
  have ev1 := ht.eventually_lt_const (u := 11 / 10 * ((φ M : ℝ))⁻¹) (by linarith)
  have ev2 := ht2.eventually_const_lt (u := 9 / 10 * ((φ M : ℝ))⁻¹) (by linarith)
  have ev3 := Filter.eventually_ge_atTop (2 ^ 20 : ℝ)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hX₀ X hX
  simp only [Function.comp, id] at h2
  have hX0 : 0 < X := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 20 * Real.log 2 ≤ Real.log X := by
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have hLpos : 0 < Real.log X := by linarith
  have hL2 : Real.log (2 * X) ≤ 21 / 20 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    linarith
  have hL2pos : 0 < Real.log (2 * X) := by
    rw [Real.log_mul (by norm_num) hX0.ne']; linarith
  have hsplit := card_primes_le_add_points M a hM ha hX0.le
  set π₁ : ℝ := (#{p ∈ Ioc 0 ⌊X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} : ℝ)
  set π₂ : ℝ := (#{p ∈ Ioc 0 ⌊2 * X⌋₊ | p.Prime ∧ p ≡ a [MOD M]} : ℝ)
  set N : ℝ := (((Sample.prime M a hM ha).points X).card : ℝ)
  have hπ₂ : 0 ≤ π₂ := Nat.cast_nonneg _
  have e1 : π₁ * Real.log X < 11 / 10 * ((φ M : ℝ))⁻¹ * X := by
    rw [div_lt_iff₀ hX0] at h1; exact h1
  have e2 : 9 / 10 * ((φ M : ℝ))⁻¹ * (2 * X) < π₂ * Real.log (2 * X) := by
    rw [lt_div_iff₀ (by positivity)] at h2; exact h2
  have e3 : π₂ * Real.log (2 * X) ≤ π₂ * (21 / 20 * Real.log X) :=
    mul_le_mul_of_nonneg_left hL2 hπ₂
  have e4 : (1 / 2) * ((φ M : ℝ))⁻¹ * X ≤ N * Real.log X := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  have : X = 2 * (φ M : ℝ) * ((1 / 2) * ((φ M : ℝ))⁻¹ * X) := by field_simp
  calc X = 2 * (φ M : ℝ) * ((1 / 2) * ((φ M : ℝ))⁻¹ * X) := this
    _ ≤ 2 * (φ M : ℝ) * (N * Real.log X) := mul_le_mul_of_nonneg_left e4 (by positivity)
    _ = N * (2 * (φ M : ℝ) * Real.log X) := by ring

lemma toAux_prime_cases {M a : ℕ} {hM : 0 < M} {ha : Nat.Coprime a M} (P : ℤ) :
    (Sample.prime M a hM ha).toAux P = P ∨ (Sample.prime M a hM ha).toAux P = -P := by
  show (if P % 4 = 1 then P else -P) = P ∨ (if P % 4 = 1 then P else -P) = -P
  split_ifs <;> simp

lemma abs_toAux_prime {M a : ℕ} {hM : 0 < M} {ha : Nat.Coprime a M} (P : ℤ) :
    |(Sample.prime M a hM ha).toAux P| = |P| := by
  rcases toAux_prime_cases (hM := hM) (ha := ha) P with h | h <;> rw [h]
  exact abs_neg P

lemma selW_toAux_prime {M a : ℕ} {hM : 0 < M} {ha : Nat.Coprime a M} {Z : ℕ} (hZ : 1 ≤ Z)
    {P : ℤ} (hP0 : 0 ≤ P) (hPp : (P.toNat).Prime) (hPZ : (Z : ℤ) < P) :
    selW Z ((Sample.prime M a hM ha).toAux P) = 1 := by
  have hfilt : (Icc 1 Z).filter (fun b : ℕ => (b : ℤ) ∣ (Sample.prime M a hM ha).toAux P) =
      {1} := by
    ext b
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨hb1, hbZ⟩, hb⟩
      have hb' : (b : ℤ) ∣ P := by
        rcases toAux_prime_cases (hM := hM) (ha := ha) P with h | h <;> rw [h] at hb
        · exact hb
        · exact (dvd_neg).1 hb
      rw [← Int.toNat_of_nonneg hP0, Int.natCast_dvd_natCast] at hb'
      rcases hPp.eq_one_or_self_of_dvd b hb' with h | h
      · exact h
      · exfalso
        have : ((P.toNat : ℕ) : ℤ) = P := Int.toNat_of_nonneg hP0
        omega
    · rintro rfl; exact ⟨⟨le_rfl, hZ⟩, one_dvd _⟩
  unfold selW
  rw [hfilt, sum_singleton, selL_one hZ]
  norm_num

/-- **Lemma 4.1, prime samples**: the upper-bound sieve weight `W(D) = (∑_{b ∣ D} ℓ_b)²` at
level `Z = ⌊X^{1/40}⌋`, normalised on `auxRange X`. -/
theorem lemma_4_1_prime (M a : ℕ) (hM : 0 < M) (ha : Nat.Coprime a M) :
    ∃ C₀ C₁ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∃ w : ℤ → ℝ, IsAuxMeasure X C₀ w ∧
      ∀ E : Finset ℤ, E ⊆ (Sample.prime M a hM ha).points X →
        ((E.card : ℝ) / (((Sample.prime M a hM ha).points X).card : ℝ)) ≤
          C₁ * ∑ D ∈ E.image (Sample.prime M a hM ha).toAux, w D := by
  obtain ⟨X₁, hX₁⟩ := card_points_prime_ge M a hM ha
  have hφ : (0 : ℝ) < φ M := by exact_mod_cast Nat.totient_pos.2 hM
  refine ⟨32 * φ M, 700 * φ M, max X₁ (2 ^ 20), fun X hX => ?_⟩
  have hXX₁ : X₁ ≤ X := le_of_max_le_left hX
  have hX20 : (2 : ℝ) ^ 20 ≤ X := le_of_max_le_right hX
  have hX1 : 1 ≤ X := le_trans (by norm_num) hX20
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set Z : ℕ := ⌊X ^ (1 / 40 : ℝ)⌋₊ with hZdef
  have hZ1 : 1 ≤ Z := Nat.le_floor (by
    rw [Nat.cast_one]; exact Real.one_le_rpow hX1 (by norm_num))
  have hZle : (Z : ℝ) ≤ X ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
  have hZX : (Z : ℝ) ≤ X := hZle.trans (by
    have := Real.rpow_le_rpow_of_exponent_le hX1 (show (1 / 40 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this)
  have hZ4 : (Z : ℝ) ^ 4 ≤ X ^ (1 / 10 : ℝ) := by
    calc (Z : ℝ) ^ 4 ≤ (X ^ (1 / 40 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hZle 4
      _ = X ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]; norm_num
  have hGlog : Real.log X / 80 ≤ selG Z := by
    have h := log_le_two_mul_selG Z
    have h' : Real.log (X ^ (1 / 40 : ℝ)) ≤ Real.log ((Z : ℝ) + 1) :=
      Real.log_le_log (by positivity) (Nat.lt_floor_add_one _).le
    rw [Real.log_rpow hXpos] at h'
    linarith
  have hG := one_le_selG hZ1
  have hXr : X ^ (1 / 10 : ℝ) / X = X ^ (-(9 / 10) : ℝ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hXpos]; norm_num
  set s := Sample.prime M a hM ha with hs
  set SW : ℝ := ∑ D ∈ auxRange X, selW Z D with hSWdef
  set N : ℝ := ((s.points X).card : ℝ) with hNdef
  have hpts : X / (2 * (φ M : ℝ) * Real.log X) ≤ N := hX₁ X hXX₁
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hpts
  -- the sample points
  have hpt : ∀ P ∈ s.points X, 0 ≤ P ∧ (P.toNat).Prime ∧ X < P ∧ (P : ℝ) ≤ 2 * X := by
    intro P hP
    simp only [hs, Sample.points, mem_filter, mem_Icc] at hP
    exact ⟨hP.1.1, hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
  have hW1 : ∀ P ∈ s.points X, selW Z (s.toAux P) = 1 := by
    intro P hP
    obtain ⟨h0, hp, h1, _⟩ := hpt P hP
    refine selW_toAux_prime hZ1 h0 hp ?_
    have : (Z : ℝ) < P := lt_of_le_of_lt hZX h1
    exact_mod_cast this
  have hmem : ∀ P ∈ s.points X, s.toAux P ∈ auxRange X := by
    intro P hP
    obtain ⟨h0, _, h1, h2⟩ := hpt P hP
    have habs : |s.toAux P| = P := by rw [hs, abs_toAux_prime, abs_of_nonneg h0]
    simp only [auxRange, mem_filter, mem_Icc]
    refine ⟨abs_le.1 ?_, ?_, ?_⟩
    · rw [habs]; exact Int.le_floor.2 (by exact_mod_cast h2)
    · rw [habs]; exact h1
    · rw [← Int.cast_abs, habs]; exact h2
  have hinj : Set.InjOn s.toAux (s.points X : Set ℤ) := by
    intro P₁ h₁ P₂ h₂ h
    have e₁ := (hpt P₁ h₁).1
    have e₂ := (hpt P₂ h₂).1
    have := congrArg (fun z : ℤ => |z|) h
    simp only [hs, abs_toAux_prime, abs_of_nonneg e₁, abs_of_nonneg e₂] at this
    exact this
  have hNSW : N ≤ SW := by
    have e : N = ∑ D ∈ (s.points X).image s.toAux, selW Z D := by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl hW1, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro D hD
    rw [mem_image] at hD
    obtain ⟨P, hP, rfl⟩ := hD
    exact hmem P hP
  have hSWpos : 0 < SW := lt_of_lt_of_le hNpos hNSW
  have hinvSW : 1 / SW ≤ 2 * (φ M : ℝ) * Real.log X / X := by
    have := one_div_le_one_div_of_le (by positivity) (hpts.trans hNSW)
    rwa [one_div_div] at this
  -- domination: `S_W ≤ 700 φ(M) N`
  have hSWle : SW ≤ 700 * (φ M : ℝ) * N := by
    have happ := (abs_le.1 (sum_selW_approx hX0 hZ1)).2
    have hK := auxK_le X
    have hK0 : 0 ≤ auxK X := le_trans (by linarith) (auxK_ge X)
    have hinvG : 1 / selG Z ≤ 80 / Real.log X := by
      have := one_div_le_one_div_of_le (by positivity) hGlog
      rwa [one_div_div] at this
    have h1 : 2 * auxK X * (1 / selG Z) ≤ 320 * X / Real.log X := by
      calc 2 * auxK X * (1 / selG Z) ≤ 2 * (2 * X) * (80 / Real.log X) := by
            gcongr; linarith
        _ = 320 * X / Real.log X := by ring
    have h2 : 2 * (Z : ℝ) ^ 4 ≤ 3 * X / Real.log X := by
      have hlog := Real.log_le_rpow_div hX0 (show (0 : ℝ) < 9 / 10 by norm_num)
      have hmul : X ^ (1 / 10 : ℝ) * X ^ (9 / 10 : ℝ) = X := by
        rw [← Real.rpow_add hXpos]; norm_num
      rw [le_div_iff₀ hL]
      have h0 : 0 ≤ X ^ (1 / 10 : ℝ) := by positivity
      have : X ^ (1 / 10 : ℝ) * Real.log X ≤ X ^ (1 / 10 : ℝ) * (X ^ (9 / 10 : ℝ) / (9 / 10)) :=
        mul_le_mul_of_nonneg_left hlog h0
      have hZ4' : 2 * (Z : ℝ) ^ 4 * Real.log X ≤ 2 * X ^ (1 / 10 : ℝ) * Real.log X := by
        gcongr
      nlinarith
    have h3 : 323 * X / Real.log X ≤ 700 * (φ M : ℝ) * N := by
      have : X / (2 * (φ M : ℝ) * Real.log X) * (700 * (φ M : ℝ)) = 350 * X / Real.log X := by
        field_simp; ring
      have h4 : 323 * X / Real.log X ≤ 350 * X / Real.log X := by
        gcongr; norm_num
      nlinarith
    have : 320 * X / Real.log X + 3 * X / Real.log X = 323 * X / Real.log X := by ring
    linarith
  refine ⟨fun D => if D ∈ auxRange X then selW Z D / SW else 0, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro D; dsimp only; split_ifs
    · exact div_nonneg (sq_nonneg _) hSWpos.le
    · exact le_rfl
  · intro D hD; simp [hD]
  · rw [Finset.sum_congr rfl (fun D hD => ite_eq_left hD), ← Finset.sum_div]
    exact div_self hSWpos.ne'
  · intro n hn hsq
    have hn0 : n ≠ 0 := by omega
    have e : ∑ D ∈ auxRange X, (if D ∈ auxRange X then selW Z D / SW else 0) * (kronecker D n : ℝ) =
        (1 / SW) * ∑ D ∈ auxRange X, selW Z D * (kronecker D n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun D hD => ?_)
      rw [ite_eq_left hD]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / SW)]
    have hb := abs_sum_selW_kronecker_le hX0 hZ1 hn0 hsq
    have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc 1 / SW * |∑ D ∈ auxRange X, selW Z D * (kronecker D n : ℝ)|
        ≤ (2 * (φ M : ℝ) * Real.log X / X) * (16 * n * X ^ (1 / 10 : ℝ)) := by
          have h16 : 16 * (n : ℝ) * (Z : ℝ) ^ 4 ≤ 16 * n * X ^ (1 / 10 : ℝ) := by gcongr
          exact mul_le_mul hinvSW (hb.trans h16) (abs_nonneg _) (by positivity)
      _ = 32 * (φ M : ℝ) * n * Real.log X * (X ^ (1 / 10 : ℝ) / X) := by ring
      _ = 32 * (φ M : ℝ) * n * Real.log X * X ^ (-(9 / 10 : ℝ)) := by rw [hXr]
  · intro p hp
    have e : ∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D),
        (if D ∈ auxRange X then selW Z D / SW else 0) =
        (∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), selW Z D) / SW := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun D hD => ite_eq_left (Finset.mem_filter.1 hD).1)
    rw [e]
    have hb := sum_selW_dvd_le hX0 hZ1 hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    calc (∑ D ∈ (auxRange X).filter (fun D : ℤ => (p : ℤ) ∣ D), selW Z D) / SW
        ≤ (SW / p + 10 * (Z : ℝ) ^ 4) / SW := div_le_div_of_nonneg_right hb hSWpos.le
      _ = 1 / p + 10 * (Z : ℝ) ^ 4 * (1 / SW) := by field_simp
      _ ≤ 1 / p + 10 * X ^ (1 / 10 : ℝ) * (2 * (φ M : ℝ) * Real.log X / X) := by
          gcongr
      _ = 1 / p + 20 * (φ M : ℝ) * Real.log X * (X ^ (1 / 10 : ℝ) / X) := by ring
      _ ≤ 1 / p + 32 * (φ M : ℝ) * Real.log X * X ^ (-(9 / 10 : ℝ)) := by
          rw [hXr]; gcongr; norm_num
  · intro E hE
    have hEinj : Set.InjOn s.toAux (E : Set ℤ) := hinj.mono (by exact_mod_cast hE)
    rw [Finset.sum_image hEinj]
    have e : ∑ P ∈ E, (if s.toAux P ∈ auxRange X then selW Z (s.toAux P) / SW else 0) =
        (E.card : ℝ) * (1 / SW) := by
      rw [Finset.sum_congr rfl (fun P hP => by
        rw [ite_eq_left (hmem P (hE hP)), hW1 P (hE hP)]), Finset.sum_const, nsmul_eq_mul]
    rw [e, div_le_iff₀ hNpos]
    have hE0 : (0 : ℝ) ≤ E.card := Nat.cast_nonneg _
    have : 1 ≤ 700 * (φ M : ℝ) * (1 / SW) * N := by
      rw [show 700 * (φ M : ℝ) * (1 / SW) * N = (700 * (φ M : ℝ) * N) / SW by ring,
        le_div_iff₀ hSWpos]
      linarith
    nlinarith

/-- **Lemma 4.1.** -/
theorem lemma_4_1 : Lemma_4_1 := by
  intro s
  cases s with
  | prime M a hM ha => exact lemma_4_1_prime M a hM ha
  | disc σ => exact lemma_4_1_disc σ

end LocalSigns

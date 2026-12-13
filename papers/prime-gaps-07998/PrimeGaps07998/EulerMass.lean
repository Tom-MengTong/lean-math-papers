import PrimeGaps07998.Radical

/-!
# A finite bound for the normalization

Under the product probability on prime supports, p is selected with
probability 1/p. Its first logarithmic moment controls the large products.
The complementary small products are injected into the actual μ²/φ sum.
-/
noncomputable section
namespace PrimeGaps.Radical
open Finset LocalMass
open scoped ArithmeticFunction

variable {P : Finset ℕ} {N : ℕ} {L : ℝ}

theorem log_mean (hP : AllPrime P) :
    ∑ S ∈ P.powerset, wt S * Real.log (value S) =
      Z P * ∑ p ∈ P, Real.log p / p := by
  induction P using Finset.induction_on with
  | empty => simp [value]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hQ := hP.sub (subset_insert _ _)
    have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have he : Z (insert p P) = (1+((p:ℝ)-1)⁻¹) * Z P := by
      rw [Z_prod,prod_insert hn,Z_prod]
    have hi : ∀ S ∈ P.powerset, wt (insert p S) * Real.log (value (insert p S)) =
        ((p:ℝ)-1)⁻¹ * (Real.log p * wt S + wt S * Real.log (value S)) := by
      intro S hs
      have hs' := mem_powerset.mp hs
      have ha : p ∉ S := fun hm => hn (hs' hm)
      have hv : value (insert p S) = p * value S := prod_insert ha
      have hw : wt (insert p S) = ((p:ℝ)-1)⁻¹ * wt S := prod_insert ha
      have hx := value_pos (hQ.sub hs')
      rw [hw,hv,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      ring
    have hpr : 1+((p:ℝ)-1)⁻¹ = p * ((p:ℝ)-1)⁻¹ := by
      linarith only [mul_inv_cancel₀ (sub_pos.mpr h).ne']
    have hid : (1+((p:ℝ)-1)⁻¹) * (Real.log p / p) = ((p:ℝ)-1)⁻¹ * Real.log p := by
      rw [hpr]
      field_simp
    rw [sum_powerset_insert hn, sum_congr rfl hi, ← mul_sum, sum_add_distrib, ← mul_sum,
      ih hQ, he, sum_insert hn]
    rw [show (∑ S ∈ P.powerset, wt S) = Z P from rfl]
    linarith only [congrArg (fun z : ℝ => Z P * z) hid]

theorem log_mean_bound (hP : AllPrime P) (hs : P ⊆ Icc 1 N) (hN : 1 ≤ N)
    (hl : Real.log N ≤ L) :
    ∑ S ∈ P.powerset, wt S * Real.log (value S) ≤ Z P * (L+6) := by
  rw [log_mean hP]
  apply mul_le_mul_of_nonneg_left _ (Z_pos hP).le
  calc
    _ = ∑ p ∈ P, Λ p / p := sum_congr rfl fun p hp => by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hP _ hp)]
    _ ≤ mangoldtSum N := sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    _ ≤ _ := (mangoldtSum_tight hN).2.trans (by linarith)

theorem small_bound (hP : AllPrime P) {T : ℝ} (ht : 0 ≤ T) :
    ∑ S ∈ P.powerset with value S ≤ ⌊Real.exp T⌋₊, wt S ≤ T + 37 := by
  let A := P.powerset.filter fun S => value S ≤ ⌊Real.exp T⌋₊
  have ha : ∀ S ∈ A, AllPrime S := fun _ hs => hP.sub (mem_powerset.mp (mem_filter.mp hs).1)
  have hi : Set.InjOn value ↑A := by
    intro S hs U hu he
    exact (value_factors (ha S hs)).symm.trans
      ((congrArg Nat.primeFactors he).trans (value_factors (ha U hu)))
  have hj : A.image value ⊆ Icc 1 ⌊Real.exp T⌋₊ := by
    intro n hn
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨value_pos (ha _ hs),(mem_filter.mp hs).2⟩
  have hh := harmonic_floor_le_one_add_log _ (Real.one_le_exp ht)
  rw [Real.log_exp] at hh
  calc
    _ = ∑ n ∈ A.image value, unscaled n := by
      rw [sum_image hi]; exact sum_congr rfl fun _ hs => (wt_eq (ha _ hs)).symm
    _ ≤ ∑ n ∈ Icc 1 ⌊Real.exp T⌋₊, unscaled n :=
      sum_le_sum_of_subset_of_nonneg hj fun n _ _ => by unfold unscaled; positivity
    _ ≤ _ := (unscaled_bounds _).2.trans (by linarith)

theorem tail_cut (hP : AllPrime P) (T : ℝ) :
    T * Z P ≤ T * (∑ S ∈ P.powerset with value S ≤ ⌊Real.exp T⌋₊, wt S) +
      ∑ S ∈ P.powerset, wt S * Real.log (value S) := by
  rw [Z,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S hs => ?_
  have h := hP.sub (mem_powerset.mp hs)
  have hw := wt_pos h
  have hv : 1 ≤ (value S : ℝ) := by exact_mod_cast value_pos h
  split
  · exact le_add_of_nonneg_right (mul_nonneg hw.le (Real.log_nonneg hv))
  · rename_i ho
    rw [Nat.le_floor_iff (Real.exp_pos T).le,← Real.log_le_iff_le_exp (by linarith)] at ho
    rw [mul_zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge ho) hw.le

theorem Z_bound (hP : AllPrime P) (hs : P ⊆ Icc 1 N) (hN : 1 ≤ N)
    (hl : Real.log N ≤ L) (hb : 100 ≤ L) : Z P ≤ 5*L := by
  let T := 2*(L+6)
  have ht : 0 ≤ T := by unfold T; linarith
  have ht' := (tail_cut hP T).trans (add_le_add
    (mul_le_mul_of_nonneg_left (small_bound hP ht) ht) (log_mean_bound hP hs hN hl))
  unfold T at ht'
  have hz : Z P ≤ 4*L+98 := by
    apply le_of_mul_le_mul_left _ (show 0 < L+6 by linarith)
    linarith only [ht']
  linarith

end PrimeGaps.Radical

import PrimeGaps07998.Sawtooth
import PrimeGaps07998.Bilinear

/-! The same finite frequency support and coefficients are used at both
real endpoints. The last block is allowed to have a single term. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Osc Ratios

theorem dyadic_strict {f : ℕ → ℂ} {C : ℝ} {J : ℕ} (hc : 0 ≤ C)
    (h : ∀ K t : ℕ, 0 < K → K ≤ t → t < 2*K → t ≤ J →
       ‖∑ k ∈ Icc K t, f k‖ ≤ C) :
    ‖∑ k ∈ Icc 1 J, f k‖ ≤ ((Nat.log 2 J:ℝ)+1) * C := by
  have aux (m t : ℕ) (ht : t ≤ J) (hm : t < 2^m) :
      ‖∑ k ∈ Icc 1 t, f k‖ ≤ m * C := by
    induction m generalizing t with
    | zero =>
      rw [pow_zero] at hm
      simp [show t = 0 by omega]
    | succ m ih =>
      rw [pow_succ,mul_comm] at hm
      push_cast
      rw [add_mul,one_mul]
      rcases lt_or_ge t (2^m) with ht'|ht'
      · exact (ih t ht ht').trans (le_add_of_nonneg_right hc)
      have hp : 0 < (2:ℕ)^m := by positivity
      have hsplit : Icc 1 t = Icc 1 (2^m-1) ∪ Icc (2^m) t := by
        ext i
        simp only [mem_union,mem_Icc]
        omega
      have hd : Disjoint (Icc 1 (2^m-1)) (Icc (2^m) t) := by
        rw [disjoint_left]
        intro i hi hi'
        simp only [mem_Icc] at hi hi'
        omega
      rw [hsplit,sum_union hd]
      exact (norm_add_le _ _).trans (add_le_add (ih _ (by omega) (by omega))
        (h _ _ hp ht' hm ht))
  simpa only [Nat.cast_succ] using aux _ J le_rfl (Nat.lt_pow_succ_log_self (by decide : 1 < 2) J)

theorem dyadic {f : ℕ → ℂ} {C : ℝ} {J : ℕ} (hc : 0 ≤ C)
    (h : ∀ K t : ℕ, 0 < K → K ≤ t → t ≤ 2*K → t ≤ J →
       ‖∑ k ∈ Icc K t, f k‖ ≤ C) :
    ‖∑ k ∈ Icc 1 J, f k‖ ≤ ((Nat.log 2 J:ℝ)+1) * C :=
  dyadic_strict hc (fun K t hk hkt ht => h K t hk hkt ht.le)

def signal (Y Z : ℝ) (J : ℕ) (W : ℤ → ℂ) (V : ℕ → ℂ)
    (a b : ℤ) (s : Finset ℕ) (k : ℕ) :=
  ∑ n ∈ Icc a b, ∑ r ∈ s, W n * V r * ((coeff J k:ℂ) *
    (e (k*(Z/(n*r))) - e (k*(Y/(n*r)))))

def blockCoeff (K J : ℕ) (V : ℕ → ℂ) (x : Pair) :=
  (K:ℂ) * (coeff J x.1:ℂ) * V x.2

theorem signal_full (Y Z : ℝ) (J : ℕ) (W : ℤ → ℂ) (V : ℕ → ℂ)
    (a b : ℤ) (s : Finset ℕ) :
    (∑ x ∈ Icc a b ×ˢ s, W x.1 * V x.2 *
      delta J (Y/(x.1*x.2)) (Z/(x.1*x.2))) =
        ∑ k ∈ Icc 1 J, signal Y Z J W V a b s k := by
  simp only [delta,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => sum_product ..)

theorem signal_band (Y Z : ℝ) (J : ℕ) (W : ℤ → ℂ) (V : ℕ → ℂ)
    (a b : ℤ) (s : Finset ℕ) {K : ℕ} (t : ℕ) (hk : 0 < K) :
    (∑ k ∈ Icc K t, signal Y Z J W V a b s k) =
    pairedBlock Y Z K W (blockCoeff K J V) (Icc K t ×ˢ s) a b := by
  rw [pairedBlock,eq_div_iff (by exact_mod_cast hk.ne' : ((K:ℝ):ℂ) ≠ 0)]
  unfold signal
  rw [sum_comm,sum_mul,raw,raw,← sum_sub_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  rw [cell,cell,sum_product,sum_product,mul_sum,mul_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl (fun k _ => ?_)
  rw [sum_mul,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl (fun r _ => ?_)
  have eq (X : ℝ) : X*Ratios.slope (k,r)/n = k*(X/(n*r)) := by unfold Ratios.slope;ring
  simp only [wave,blockCoeff,eq,Complex.ofReal_natCast]
  ring

theorem coeff_le {K t J : ℕ} (hk : 0 < K) (ht : t ≤ J)
    {s : Finset ℕ} {B : ℝ} {V : ℕ → ℂ} (hv : ∀ r ∈ s, ‖V r‖ ≤ B) :
    ∀ x ∈ Icc K t ×ˢ s, ‖blockCoeff K J V x‖ ≤ B := by
  rintro ⟨k,r⟩ h
  obtain ⟨hk',hr⟩ := mem_product.mp h
  obtain ⟨h1,h2⟩ := mem_Icc.mp hk'
  have hk1 : 0 < k := hk.trans_le h1
  have hkl : (K:ℝ) ≤ k := by exact_mod_cast h1
  have hb : (K:ℝ)*|coeff J k| ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (coeff_bound (mem_Icc.mpr ⟨hk1,h2.trans ht⟩))
      (by positivity : 0 ≤ (K:ℝ))).trans ?_
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact hkl
  simp only [blockCoeff,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hv r hr)

end PrimeGaps.Fejer

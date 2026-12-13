import PrimeGaps07998.FreeBlock

/-! Uniform in both cutoffs. The natural interval may be empty, and no
floor values are approximated at the endpoints. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Real
variable {L W X : ℝ} {N : ℕ}

theorem int_block (f : ℝ → ℝ) (K t : ℕ) :
    (∑ n ∈ Icc K t, f n) = ∑ n ∈ Icc (K:ℤ) t, f n := by
  refine sum_bij' (fun n _ => (n:ℤ)) (fun n _ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc,Int.ofNat_le];exact fun _ h => h
  · intro n hn
    rw [mem_Icc] at hn ⊢
    omega
  · intro n _;exact Int.toNat_natCast _
  · intro n hn
    exact Int.toNat_of_nonneg (by have := (mem_Icc.mp hn).1;omega)
  · intro n _;simp only [Int.cast_natCast]

theorem dyadic_abs {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ K t : ℕ, 0 < K → K ≤ t → t < 2*K → t ≤ N →
       |∑ k ∈ Icc K t, f k| ≤ C) :
    |∑ k ∈ Icc 1 N, f k| ≤ ((Nat.log 2 N:ℝ)+1) * C := by
  have hh := dyadic_strict (f:=fun n => (f n:ℂ)) (J:=N) hc (fun K t hk hkt ht hn => by
    simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using h K t hk hkt ht hn)
  simpa only [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using hh

theorem psi_prefix (hl : 1 ≤ L) (hx : 0 < X) (hw : 1 ≤ W)
    (hN : (N:ℝ) ≤ exp (2*L)) (h₂ : X ≤ W^3) (h₃ : (N:ℝ)^3 ≤ W^2*X) :
    |∑ n ∈ Icc 1 N, psi (X/n)| ≤ 25000000*L^2*W := by
  have hl' := zero_lt_one.trans_le hl
  have hw' := zero_lt_one.trans_le hw
  refine le_trans (dyadic_abs (C:=4801800*L*W) (by positivity) ?_) ?_
  · intro K t hk hkt ht hn
    have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
    have ht' : (t:ℝ)+1 ≤ 4*K := by
      exact_mod_cast (show t+1 ≤ 4*K by omega)
    have hkN : (K:ℝ) ≤ N := by exact_mod_cast hkt.trans hn
    rw [int_block (fun x => psi (X/x)) K t]
    have hkk : (K:ℝ) ≤ ((K:ℤ):ℝ) := by simp
    have ht'' : ((t:ℤ):ℝ)+1 ≤ 4*K := by simpa using ht'
    refine (free_psi hx hk' hkk ht'' (Int.ofNat_le.mpr hkt) hw h₂
      (le_trans (by gcongr : (K:ℝ)^3 ≤ (N:ℝ)^3) h₃)).trans ?_
    have hh := (log_bounds hl hk (hkN.trans hN)).1
    linarith only [mul_le_mul_of_nonneg_right hh hw'.le]
  · refine (mul_le_mul_of_nonneg_right (log_cap hl hN) (by positivity)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg L) hw'.le]

theorem psi_range (hl : 1 ≤ L) (hx : 0 < X) (hw : 1 ≤ W)
    (hN : (N:ℝ) ≤ exp (2*L)) (h₂ : X ≤ W^3) (h₃ : (N:ℝ)^3 ≤ W^2*X) (l : ℕ) :
    |∑ n ∈ Ioc l N, psi (X/n)| ≤ 50000000*L^2*W := by
  have hw' := zero_lt_one.trans_le hw
  rcases le_total N l with h|h
  · rw [Ioc_eq_empty_of_le h,sum_empty,abs_zero]; positivity
  have hm : (l:ℝ) ≤ N := by exact_mod_cast h
  have h' := psi_prefix hl hx hw (hm.trans hN) h₂ ((pow_le_pow_left₀
    (Nat.cast_nonneg _) hm 3).trans h₃)
  have H := psi_prefix hl hx hw hN h₂ h₃
  rw [← PrimeGaps.Sharp.sub_step _ _ h (fun n => psi (X/n))]
  exact (abs_sub _ _).trans ((add_le_add H h').trans_eq (by ring))

end PrimeGaps.Fejer

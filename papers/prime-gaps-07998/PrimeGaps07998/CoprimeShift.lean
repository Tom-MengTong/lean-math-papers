import PrimeGaps07998.UniformRectangle

/-!
# Exact coprimality removal

Both coordinates are divided by the common divisor t. The height scale
changes from M to M/t, the endpoints from X to X/t². In particular the
window length at the new scale is still admissible.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Ratios Real Finset
open scoped ArithmeticFunction.Moebius

def mu (t : ℕ) : ℂ := ((μ t:ℝ):ℂ)

theorem mu_le (t : ℕ) : ‖mu t‖ ≤ 1 := by
  rw [mu,Complex.norm_real,Real.norm_eq_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=t)

theorem coprime_sum {n r Q : ℕ} (hn : 0 < n) (hr : r ∈ Icc 1 Q) (z : ℂ) :
    (if n.Coprime r then z else 0) =
    ∑ t ∈ Icc 1 Q, mu t * (if t ∣ n then if t ∣ r then z else 0 else 0) := by
  obtain ⟨hr',hrQ⟩ := mem_Icc.mp hr
  have he : (Icc 1 Q).filter (fun t => t ∣ n ∧ t ∣ r) = (n.gcd r).divisors := by
    ext t
    rw [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2,(Nat.gcd_pos_of_pos_left r hn).ne'⟩,
      fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.2 hr',(Nat.le_of_dvd hr' h.1.2).trans hrQ⟩,h.1⟩⟩
  calc
    _ = (∑ t ∈ (n.gcd r).divisors, mu t) * z := by
      rw [mu_sum]
      simp [Nat.Coprime]
    _ = _ := by
      rw [← he,sum_mul,sum_filter]
      refine sum_congr rfl (fun t _ => ?_)
      by_cases h₁ : t ∣ n <;> by_cases h₂ : t ∣ r <;> simp [h₁,h₂]
  where
    mu_sum (k : ℕ) : (∑ t ∈ k.divisors, mu t) = if k = 1 then 1 else 0 := by
      unfold mu
      rw [← Complex.ofReal_sum,sum_mu_divisors]
      split <;> simp

theorem summult {t : ℕ} (ht : 0 < t) (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Icc 1 N, if t ∣ n then f n else 0) =
    ∑ k ∈ Icc 1 (N/t), f (k*t) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => k*t) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk',hle⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk' ht,(Nat.le_div_iff_mul_le ht).mp hle⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ e => Nat.mul_right_cancel ht e
  · intro n hn
    obtain ⟨hn',hd⟩ := mem_filter.mp hn
    obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn'
    exact ⟨n/t,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) ht,
      Nat.div_le_div_right hnN⟩,Nat.div_mul_cancel hd⟩

def coprimeRect (Y Z : ℝ) (W V : ℕ → ℂ) (N Q : ℕ) :=
  ∑ n ∈ Icc 1 N, ∑ r ∈ Icc 1 Q, if n.Coprime r then each Y Z W V n r else 0

def stepWeight (W : ℕ → ℂ) (t : ℕ) (k : ℕ) := W (k*t)

theorem step_each (Y Z : ℝ) (W V : ℕ → ℂ) (n r t : ℕ) :
    each Y Z W V (n*t) (r*t) =
      each (Y/t^2) (Z/t^2) (stepWeight W t) (stepWeight V t) n r := by
  have he (X : ℝ) : X/((↑(n*t):ℝ)*↑(r*t)) = X/t^2/(n*r) := by push_cast;ring
  simp only [each,stepWeight,he]

theorem coprime_exact (Y Z : ℝ) (W V : ℕ → ℂ) (N Q : ℕ) :
    coprimeRect Y Z W V N Q =
      ∑ t ∈ Icc 1 Q, mu t *
        rectangle (Y/t^2) (Z/t^2) (stepWeight W t) (stepWeight V t) (N/t) (Q/t) := by
  let F := each Y Z W V
  calc
    coprimeRect Y Z W V N Q = ∑ n ∈ Icc 1 N, ∑ t ∈ Icc 1 Q, ∑ r ∈ Icc 1 Q,
        mu t * (if t ∣ n then if t ∣ r then F n r else 0 else 0) := by
      refine sum_congr rfl (fun n hn => ?_)
      rw [sum_comm (s:=Icc 1 Q) (t:=Icc 1 Q) (f:=fun t r =>
        mu t * (if t ∣ n then if t ∣ r then F n r else 0 else 0))]
      exact sum_congr rfl (fun r hr => coprime_sum (mem_Icc.mp hn).1 hr _)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun t ht => ?_)
      have ht' : 0 < t := (mem_Icc.mp ht).1
      simp_rw [← mul_sum]
      congr 1
      calc
        _ = ∑ n ∈ Icc 1 N, if t ∣ n then ∑ r ∈ Icc 1 Q,
            (if t ∣ r then F n r else 0) else 0 := by
          refine sum_congr rfl (fun n _ => ?_)
          by_cases h : t ∣ n <;> simp [h]
        _ = _ := by
          rw [summult ht']
          refine sum_congr rfl (fun n _ => ?_)
          rw [summult ht']
          exact sum_congr rfl (fun r _ => step_each _ _ _ _ _ _ _)

end PrimeGaps.Fejer

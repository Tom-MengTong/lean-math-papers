import PrimeGaps07998.PrimeStair

/-! Finite Laplace comparison on the actual product of primes.
No prime number theorem, zeta limit, or asymptotic Euler product is assumed. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Height
open Finset Real Radical LocalMass
variable {L : ℝ} {P : Finset ℕ} {n N : ℕ}

def damp (L : ℝ) (n : ℕ) := exp (-8 * (log n/L))
def hit (L : ℝ) (p : ℕ) := (1-damp L p)/p
def decay (L : ℝ) (P : Finset ℕ) := ∑ p ∈ P, hit L p

theorem damp_pos (L : ℝ) (n : ℕ) : 0 < damp L n := exp_pos _

theorem damp_step (hl : 0 < L) (hn : 0 < n) :
    (L/8)*(damp L n - damp L (n+1)) ≤ damp L n / n := by
  have hn' : (0:ℝ) < n := by positivity
  have hh : log ((n+1:ℝ)/n) ≤ 1/n := by
    refine (log_le_sub_one_of_pos (by positivity : 0 < (n+1:ℝ)/n)).trans_eq ?_
    field_simp;ring
  have he : damp L n * (1-8/(L*n)) ≤ damp L (n+1) := by
    have h : 1-8/(L*n) ≤ exp (-8*(log ((n+1:ℝ)/n)/L)) := by
      refine le_trans ?_ (add_one_le_exp _)
      rw [show 8 / (L*n:ℝ) = 8 * (1 / (n:ℝ) / L) by ring]
      linarith only [div_le_div_of_nonneg_right hh hl.le]
    refine (mul_le_mul_of_nonneg_left h (damp_pos L n).le).trans_eq ?_
    unfold damp
    rw [← exp_add,log_div (by positivity) hn'.ne',Nat.cast_add,Nat.cast_one]
    ring_nf
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by positivity : 0 ≤ L/8)).trans_eq ?_
  field_simp
  ring

theorem damp_lower (hl : 0 < L) (h : L = log (N+1:ℝ)) :
    (L/8)*(1-exp (-8)) ≤ ∑ n ∈ Icc 1 N, damp L n/n := by
  have hs := sum_le_sum (s:=Icc 1 N) fun n hn => damp_step hl (mem_Icc.mp hn).1
  have he : ∑ n ∈ Icc 1 N, (damp L n - damp L (n+1)) = damp L 1 - damp L (N+1) := by
    clear h hs
    induction N with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),ih];ring
  rw [← mul_sum,he] at hs
  simpa only [damp,Nat.cast_one,log_one,zero_div,mul_zero,exp_zero,Nat.cast_add,← h,
    div_self hl.ne',mul_one] using hs

theorem damp_prod (hp : AllPrime P) (L : ℝ) :
    damp L (value P) = ∏ p ∈ P, damp L p := by
  have hh : ∀ p ∈ P, (p:ℝ) ≠ 0 := fun p hm => by exact_mod_cast (hp p hm).ne_zero
  simp only [damp,value,Nat.cast_prod,log_prod hh,sum_div,mul_sum,exp_sum]

theorem product_eq (hp : AllPrime P) (L : ℝ) :
    (∑ S ∈ P.powerset, wt S * damp L (value S)) = Z P * ∏ p ∈ P, (1-hit L p) := by
  calc
    _ = ∏ p ∈ P, (1+((p:ℝ)-1)⁻¹*damp L p) := by
      rw [prod_one_add]
      exact sum_congr rfl fun S hs => by rw [prod_mul_distrib,damp_prod (hp.sub (mem_powerset.mp hs))];rfl
    _ = _ := by
      rw [Z_prod,← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
      have h₂ := sub_pos.mpr h₁
      have h₃ := zero_lt_one.trans h₁
      unfold hit
      field_simp
      ring

theorem product_upper (hp : AllPrime P) (L : ℝ) :
    (∑ S ∈ P.powerset, wt S * damp L (value S)) ≤ Z P * exp (-decay L P) := by
  rw [product_eq hp,decay,← sum_neg_distrib,Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (Z_pos hp).le
  · intro p h
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
    rw [sub_nonneg,hit,div_le_one (zero_lt_one.trans h₁)]
    linarith [damp_pos L p]
  · intro p _
    linarith [add_one_le_exp (-hit L p)]

theorem damp_upper (N : ℕ) (hl : 0 < L) :
    (∑ n ∈ Icc 1 N, damp L n/n) ≤ Z (small N)*exp (-decay L (small N)) := by
  have hc : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ small N := by
    intro n hn p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2⟩,hp⟩
  have hd := dominate (primes N) hc (fun S => √(damp L (value S)))
  simp only [sq_sqrt (damp_pos _ _).le] at hd
  refine le_trans (sum_le_sum ?_) (hd.trans (product_upper (primes N) L))
  intro n hn
  have hp := value_pos ((primes N).sub (hc n hn))
  have he : value n.primeFactors ≤ n :=
    Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.prod_primeFactors_dvd _)
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  have ht := log_le_log (by positivity) (Nat.cast_le.mpr he : (value n.primeFactors:ℝ) ≤ n)
  linarith only [div_le_div_of_nonneg_right ht hl.le]

end PrimeGaps.Height

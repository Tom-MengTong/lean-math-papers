import Savings
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors

/-! An elementary divisor average for injective parametrisations.
It also bounds the rows with too many distinct prime factors. -/

open Finset Real
namespace FourSelmer
noncomputable section

variable {S : Finset ℕ} {f : ℕ → ℕ} {Y j : ℕ}

theorem multiples_rows (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y) (d : ℕ) :
    ((S.filter fun p => d ∣ f p).card:ℝ) ≤ Y * (d:ℝ)⁻¹ := by
  have h : (S.filter fun p => d ∣ f p).card ≤ Y / d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card_of_injOn f ?_ (hi.mono (filter_subset _ _))
    intro p hp
    exact mem_filter.mpr ⟨hf p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  rw [← div_eq_mul_inv]
  by_cases h₀ : d = 0
  · simpa [h₀] using (Nat.cast_le (α:=ℝ)).mpr h
  refine (Nat.cast_le.mpr h).trans ?_
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀))]
  exact_mod_cast Nat.div_mul_le_self Y d

theorem divisor_lower (n : ℕ) (hn : 0 < n) :
    (2:ℝ)^n.primeFactors.card ≤ n.divisors.card := by
  have h : n.primeFactors.powerset.card ≤ n.divisors.card := by
    refine card_le_card_of_injOn (fun s : Finset ℕ => ∏ p ∈ s, p) ?_ ?_
    · intro s hs
      exact Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset _ _ id
        (mem_powerset.mp hs)).trans n.prod_primeFactors_dvd,hn.ne'⟩
    intro s hs t ht he
    have h₁ : ∀ p ∈ s, Nat.Prime p := fun _ h =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h)
    have h₂ : ∀ p ∈ t, Nat.Prime p := fun _ h =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)
    exact (Nat.primeFactors_prod h₁).symm.trans
      ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod h₂))
  rw [card_powerset] at h
  exact_mod_cast h

theorem divisor_average (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y)
    (hy : Y ≤ 2^j) :
    ∑ p ∈ S, (2:ℝ)^(f p).primeFactors.card ≤ (Y:ℝ)*(1+j) := by
  have he (p : ℕ) (hp : p ∈ S) :
      (f p).divisors = (Ioc 0 Y).filter fun d => d ∣ f p := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (hf p hp)
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 h₁,
      (Nat.le_of_dvd h₁ h.1).trans h₂⟩,h.1⟩,fun h => ⟨h.2,h₁.ne'⟩⟩
  have hrec : ∑ d ∈ Ioc 0 Y, (d:ℝ)⁻¹ ≤ 1+j := by
    rw [← sum_filter_add_sum_filter_not (Ioc 0 Y) (fun d => d = 1)]
    have h₁ : (Ioc 0 Y).filter (fun d => d = 1) ⊆ {1} :=
      fun d h => mem_singleton.mpr (mem_filter.mp h).2
    refine add_le_add ((sum_le_sum_of_subset_of_nonneg h₁ (fun i _ _ => by positivity)).trans
      (by simp)) (reciprocal_cost _ ?_)
    intro d hd
    obtain ⟨hd',hne⟩ := mem_filter.mp hd
    obtain ⟨hp,hq⟩ := mem_Ioc.mp hd'
    exact ⟨by omega,hq.trans hy⟩
  calc
    _ ≤ ∑ p ∈ S, ((f p).divisors.card:ℝ) :=
      sum_le_sum fun p hp => divisor_lower _ (mem_Ioc.mp (hf p hp)).1
    _ = ∑ p ∈ S, ∑ d ∈ Ioc 0 Y, if d ∣ f p then (1:ℝ) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [he p hp,sum_boole]
    _ ≤ _ := by
      rw [sum_comm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hrec (Nat.cast_nonneg _))
      rw [mul_sum]
      refine sum_le_sum fun d _ => ?_
      rw [sum_boole]
      exact multiples_rows hi hf d

def many (S : Finset ℕ) (f : ℕ → ℕ) (h : ℕ) :=
  S.filter fun p => h < (f p).primeFactors.card ^ 2

theorem many_bound (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y)
    (hy : Y ≤ 2^j) (h : ℕ) :
    ((many S f h).card:ℝ)*2^(Nat.sqrt h) ≤ (Y:ℝ)*(1+j) := by
  calc
    _ = ∑ _ ∈ many S f h, (2:ℝ)^Nat.sqrt h := by simp
    _ ≤ ∑ p ∈ many S f h, (2:ℝ)^(f p).primeFactors.card := by
      refine sum_le_sum fun p hp => pow_le_pow_right₀ (by norm_num) ?_
      have H := (mem_filter.mp hp).2
      exact le_of_not_gt fun he => H.not_ge
        ((Nat.pow_le_pow_left he.le _).trans (Nat.sqrt_le' _))
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
      (divisor_average hi hf hy)

#print axioms multiples_rows
#print axioms divisor_average
#print axioms many_bound
end
end FourSelmer

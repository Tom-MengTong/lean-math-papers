import Mathlib.Data.Nat.GCD.BigOperators
import DivisorMean
import Mathlib.Data.Nat.Sqrt

/-! The divisor average makes the rows with t > sqrt h negligible
to every polynomial order in h. -/

open Finset Real
namespace FourSelmer
noncomputable section

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem sqrt_scale {h : ℕ} (hh : 1 ≤ h) :
    (h:ℝ) ≤ 4*(Nat.sqrt h:ℝ)^2 := by
  have hs : (1:ℕ) ≤ Nat.sqrt h := Nat.le_sqrt.mpr (by simpa using hh)
  have h₁ : h < (Nat.sqrt h+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt h
  have h₂ : h ≤ 4*(Nat.sqrt h)^2 := by
    have := Nat.pow_le_pow_left (show Nat.sqrt h+1 ≤ 2*Nat.sqrt h by omega) 2
    nlinarith
  exact_mod_cast h₂

def tailCost (r : ℕ) := (64:ℝ)^r * ((2*r).factorial:ℝ)

theorem sqrt_decay {h : ℕ} (hh : 1 ≤ h) (r : ℕ) :
    (h:ℝ)^r ≤ 2^(Nat.sqrt h) * tailCost r := by
  let x : ℝ := Nat.sqrt h/4
  have hx : 0 ≤ x := by unfold x; positivity
  have hl : (h:ℝ) ≤ 64*x^2 := by unfold x; linarith [sqrt_scale hh]
  have he : exp (2*x) ≤ (2:ℝ)^(Nat.sqrt h) := by
    conv_rhs => rw [← Real.exp_log (by norm_num : (0:ℝ)<2),← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    unfold x
    linarith [mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (α:=ℝ) (Nat.sqrt h))]
  have hs := exp_saving hx (2*r)
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hs
  calc
    _ ≤ (64*x^2)^r := pow_le_pow_left₀ (Nat.cast_nonneg h) hl r
    _ = (64:ℝ)^r * x^(2*r) := by rw [mul_pow,pow_mul]
    _ ≤ 64^r * (2^(Nat.sqrt h) * ((2*r).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right he (by positivity)))
        (by positivity)
    _ = _ := by unfold tailCost; ring

theorem many_saving {S : Finset ℕ} {f : ℕ → ℕ} {Y D h : ℕ}
    (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y)
    (hy : Y ≤ 2^(D*h^2)) (hh : 1 ≤ h) (r : ℕ) :
    ((many S f h).card:ℝ) * (h:ℝ)^r ≤
      (Y:ℝ)*(1+D)*tailCost (r+2) := by
  have ht := many_bound hi hf hy h
  push_cast at ht
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : 1+(D:ℝ)*h^2 ≤ (1+D:ℝ)*h^2 := by nlinarith
  have hp : 0 ≤ tailCost (r+2) := by unfold tailCost; positivity
  have h₂ := mul_le_mul_of_nonneg_right (ht.trans
    (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg Y))) hp
  have h₃ := mul_le_mul_of_nonneg_left (sqrt_decay hh (r+2))
    (Nat.cast_nonneg (α:=ℝ) (many S f h).card)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (h:ℝ)^2)
  refine le_trans (le_of_eq ?_) (h₃.trans ?_)
  · ring
  · refine le_trans (le_of_eq ?_) (h₂.trans_eq ?_) <;> ring

#print axioms sqrt_decay
#print axioms many_saving
end
end FourSelmer

/-! Uniform estimates for the two coprimality exclusions. -/

open Finset Real
namespace FourSelmer
noncomputable section

variable {S : Finset ℕ} {f : ℕ → ℕ} {M Y h : ℕ} {A : Finset (ZMod M)} {l : List ℕ}

def hits (S : Finset ℕ) (f : ℕ → ℕ) (l : List ℕ) :=
  l.toFinset.biUnion fun q => S.filter fun p => q ∣ f p

theorem no_hit (ha : Allowed A) (hl : l ∈ tuples (2*h) (window A h)) {p : ℕ}
    (hp : p ∈ S) (hn : p ∉ hits S f l) : ∀ q ∈ l, (f p).Coprime q := by
  intro q hq
  have hh := (ha.pool h q (((mem_tuples _ _ _).mp hl).2.1 q hq)).1
  exact (hh.coprime_iff_not_dvd.mpr (fun hd =>
    hn (mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,mem_filter.mpr ⟨hp,hd⟩⟩))).symm

theorem hit_bound (ha : Allowed A) (hl : l ∈ tuples (2*h) (window A h)) (hh : 1 ≤ h)
    (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y) :
    ((hits S f l).card:ℝ) ≤ 2*h * (Y*exp (-2*h)) := by
  have he := (List.toFinset_card_of_nodup (pairwise_distinct (ha.pool h) hl)).trans
    ((mem_tuples _ _ _).mp hl).1
  calc
    _ ≤ ∑ q ∈ l.toFinset, ((S.filter fun p => q ∣ f p).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _ ∈ l.toFinset, (Y:ℝ)*exp (-2*h) := by
      refine sum_le_sum fun q hq => (multiples_rows hi hf q).trans ?_
      have hmem := ((mem_tuples _ _ _).mp hl).2.1 q (List.mem_toFinset.mp hq)
      have hq' := ((mem_primePool A _ _ q).mp hmem).2.1
      rw [neg_mul,exp_neg]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) ?_) (Nat.cast_nonneg _)
      exact le_trans (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h] :
        (2:ℝ)*h ≤ 79*h)) ((lower_endpoint hh).1.trans hq'.le)
    _ = _ := by rw [sum_const,nsmul_eq_mul,he]; push_cast; rfl

theorem hit_saving (ha : Allowed A) (hl : l ∈ tuples (2*h) (window A h)) (hh : 1 ≤ h)
    (hi : Set.InjOn f S) (hf : ∀ p ∈ S, f p ∈ Ioc 0 Y) (r : ℕ) :
    ((hits S f l).card:ℝ)*(h:ℝ)^r ≤ 2*Y*((r+1).factorial:ℝ) := by
  refine (mul_le_mul_of_nonneg_right (hit_bound ha hl hh hi hf) (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (exp_saving (Nat.cast_nonneg h) (r+1)) (show (0:ℝ) ≤ 2*Y by positivity))
  ring

#print axioms hit_saving
end
end FourSelmer

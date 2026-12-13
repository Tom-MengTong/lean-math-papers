import PrimeGaps07998.JumpSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Jump errors count actual factors, not distinct products. The extension
to a full interval takes place only after passing to a nonnegative function. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Finset Real

theorem sum_fibers {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ} {g : ι → κ}
    (hm : ∀ i ∈ s, g i ∈ t) {C : ℝ} (hc : ∀ k ∈ t, ((s.filter fun i => g i = k).card:ℝ) ≤ C)
    (f : κ → ℝ) (hf : ∀ k ∈ t, 0 ≤ f k) :
    (∑ i ∈ s, f (g i)) ≤ C * ∑ k ∈ t, f k := by
  rw [← sum_fiberwise_of_maps_to hm,mul_sum]
  refine sum_le_sum (fun k hk => ?_)
  calc
    _ = ∑ _i ∈ s.filter (fun i => g i = k), f k := by
      exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hc k hk) (hf k hk)

def product (x : ℤ × ℕ) : ℤ := x.1*x.2

theorem fiber_le_divisors {s : Finset (ℤ × ℕ)} {k : ℤ} (hk : 0 < k) :
    #(s.filter (fun x => product x = k)) ≤ k.toNat.divisors.card := by
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro x hx
    have he := (mem_filter.mp hx).2
    have hd : (x.2:ℤ) ∣ (k.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg hk.le,← he,product]
      exact dvd_mul_left _ _
    exact Nat.mem_divisors.mpr ⟨by exact_mod_cast hd,by omega⟩
  · rintro ⟨a,r⟩ ha ⟨b,t⟩ hb hrt
    change r = t at hrt
    subst t
    have ea := (mem_filter.mp ha).2
    have eb := (mem_filter.mp hb).2
    change a*(r:ℤ) = k at ea
    change b*(r:ℤ) = k at eb
    have hr : (r:ℤ) ≠ 0 := by
      intro hr
      rw [hr,mul_zero] at ea
      omega
    rw [mul_right_cancel₀ hr (ea.trans eb.symm)]

def span (P : ℝ) : Finset ℤ := Icc ⌈P⌉ ⌊4*P-1⌋
theorem mem_span {P : ℝ} {k : ℤ} : k ∈ span P ↔ P ≤ k ∧ (k:ℝ)+1 ≤ 4*P := by
  rw [span,mem_Icc,Int.ceil_le,Int.le_floor,le_sub_iff_add_le]

theorem span_bounds {P : ℝ} (hp : 1 ≤ P) :
    P ≤ (⌈P⌉:ℤ) ∧ (⌊4*P-1⌋:ℤ)+ (1:ℝ) ≤ 4*P ∧ ⌈P⌉ ≤ ⌊4*P-1⌋ := by
  refine ⟨Int.le_ceil _,by linarith [Int.floor_le (4*P-1)],?_⟩
  rw [Int.le_floor]
  linarith [Int.ceil_lt_add_one P]

theorem product_charge {P X C : ℝ} {s : Finset (ℤ × ℕ)} (hp : 1 ≤ P)
    (hx : X ≠ 0) (hs : ∀ x ∈ s, product x ∈ span P)
    (hc : ∀ k ∈ span P, (k.toNat.divisors.card:ℝ) ≤ C) (J : ℕ) :
    (∑ x ∈ s, charge J (X/(x.1*x.2))) ≤ C * cost J P X := by
  obtain ⟨hl,hu,hab⟩ := span_bounds hp
  have hpos (k : ℤ) (hk : k ∈ span P) : 0 < k := by
    have hk' := zero_lt_one.trans_le (hp.trans (mem_span.mp hk).1)
    exact_mod_cast hk'
  have hc' : 0 ≤ C :=
    (Nat.cast_nonneg _).trans (hc ⌈P⌉ (mem_Icc.mpr ⟨le_rfl,hab⟩))
  have hb (k : ℤ) (hk : k ∈ span P) :
      ((s.filter fun x => product x = k).card:ℝ) ≤ C :=
    (Nat.cast_le.mpr (fiber_le_divisors (hpos k hk))).trans (hc k hk)
  have h := sum_fibers hs hb (fun k => charge J (X/k)) (fun _ _ => charge_nonneg _ _)
  simp only [product,Int.cast_mul,Int.cast_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sum_charge hx (zero_lt_one.trans_le hp) hl hu hab J) hc')

end PrimeGaps.Fejer

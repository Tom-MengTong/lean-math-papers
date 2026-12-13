import PrimeGaps07998.JumpRows

/-!
# The exact mass transfer for a prime jump

The companion row and its owner have weights in ratio p−1. The
self-neighbour term at q=p leaves a *positive* z_p correction.
-/
noncomputable section
namespace PrimeGaps.Pair
open Finset
open scoped ArithmeticFunction

theorem jump_sum {p : ℕ} (hp : p.Prime) (K : ℕ) (L t : ℝ) (f g : Column) :
    main K L (t - scale L p) (jump K p f) (jump K p g) =
      ∑ n ∈ ids K with p ∣ n, mass L n *
        ((p:ℝ) * row K L t f g n + scale L p * f n * g n) := by
  let F := fun n => mass L n * row K L (t-scale L p) (jump K p f) (jump K p g) n
  let B := fun n => mass L n * (((p:ℝ)-1) * row K L t f g n + 2 * scale L p * f n * g n)
  have hsrc : (∑ k ∈ ids K with ¬p ∣ k, F k) = ∑ n ∈ ids K with p ∣ n, B n := by
    rw [ids,sum_multiples hp.pos,sum_filter,sum_filter]
    refine sum_congr rfl fun k hk => ?_
    by_cases hd : p ∣ k
    · simp [hd,B,mass_repeat hp hd]
    by_cases hu : k*p ≤ K
    · rw [ite_eq_left hd,ite_eq_left hu]
      unfold F B
      rw [on_source hp (mem_Icc.mp hk).1 hd hu,mass_mul_prime hp hd,primeWeight]
      have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
      have h' := sub_pos.mpr h
      field_simp
    · simp [hd,hu,F,off_source hd hu]
  change (∑ k ∈ ids K, F k) = _
  rw [← sum_filter_add_sum_filter_not (ids K) (fun k => p ∣ k),hsrc,← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  unfold F B
  rw [on_target (mem_filter.mp hk).2]
  ring

def first (K : ℕ) (L t : ℝ) (f g : Column) (p : ℕ) :=
  ∑ k ∈ ids K with p ∣ k, mass L k * row K L t f g k

theorem jump_weighted {p : ℕ} (hp : p.Prime) (K : ℕ) (L t : ℝ) (f g : Column) :
    linkWeight L p * main K L (t-scale L p) (jump K p f) (jump K p g) =
      scale L p * first K L t f g p + scale L p ^ 2 / p * charged K L f g p := by
  have h : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [jump_sum hp,first,charged,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [linkWeight,ArithmeticFunction.vonMangoldt_apply_prime hp,div_right_comm]
  change scale L p / p * _ = _
  field_simp

theorem first_total (K : ℕ) (L t : ℝ) (f g : Column) :
    ∑ p ∈ low K, scale L p * first K L t f g p =
      ∑ k ∈ ids K, scale L k * mass L k * row K L t f g k := by
  let w : Column := row K L t f g
  let o : Column := fun _ => 1
  have h : ∀ p : ℕ, first K L t f g p = charged K L w o p := by
    intro p
    simp [first,charged,w,o]
  simp only [h,scale,div_mul_eq_mul_div,← sum_div]
  rw [log_charged,logDiag]
  unfold o w
  exact congrArg (· / L) (sum_congr rfl fun _ _ => by ring)

def residualPrime (K : ℕ) (L : ℝ) (f g : Column) :=
  ∑ p ∈ low K, scale L p ^ 2 / p * charged K L f g p

def qMain (K : ℕ) (L t : ℝ) (f g : Column) :=
  ∑ k ∈ ids K, mass L k * (1 - t + scale L k) * row K L t f g k

theorem exact_main (K : ℕ) (L t : ℝ) (f g : Column) :
    edgeMain K L t f g + (1-t) * main K L t f g =
      qMain K L t f g + residualPrime K L f g := by
  have he : edgeMain K L t f g =
      ∑ p ∈ low K, (scale L p * first K L t f g p +
        scale L p ^ 2 / p * charged K L f g p) :=
    sum_congr rfl fun p hp => jump_weighted (Radical.base_primes K p hp) K L t f g
  rw [he,sum_add_distrib,first_total,add_right_comm,residualPrime,main_rows,mul_sum,
    ← sum_add_distrib,qMain]
  exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)

end PrimeGaps.Pair

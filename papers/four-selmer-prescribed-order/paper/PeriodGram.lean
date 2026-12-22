import PeriodCancellation
import TwistOverlap

/-! Mean square for a family of centred, complex-valued periodic
functions. All exceptional pairs are charged to their actual gcd. -/
open Finset
open scoped ComplexConjugate
namespace FourSelmer.Period
noncomputable section

abbrev Tests := ∀ d : ℕ, ZMod d → ℂ
def total (D : Finset ℕ) (F : Tests) (p : ℕ) := ∑ d ∈ D, F d (p:ZMod d)
def energy (D : Finset ℕ) (F : Tests) (a N : ℕ) :=
  ∑ i ∈ range N, ‖total D F (a+i)‖^2

theorem expand (D : Finset ℕ) (F : Tests) (a N : ℕ) :
    (energy D F a N:ℂ) =
      ∑ d ∈ D, ∑ e ∈ D, correlation (F d) (F e) a N := by
  simp only [energy,total,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj',
    map_sum,correlation]
  rw [sum_comm (s:=D) (t:=D)]
  conv_rhs =>
    arg 2; ext e; rw [sum_comm]
  rw [sum_comm (s:=D) (t:=range N)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by rw [sum_mul]

structure Controlled (D : Finset ℕ) (F : Tests) (B C : ℝ) : Prop where
  pos : ∀ d ∈ D, 0 < d
  bound : ∀ d ∈ D, ∀ x, ‖F d x‖ ≤ B
  size : ∀ d ∈ D, (d:ℝ) ≤ C
  centered : ∀ d ∈ D, ∀ [NeZero d], (∑ x, F d x) = 0

variable {D : Finset ℕ} {F : Tests} {B C δ : ℝ}

theorem row (H : Controlled D F B C) (a N d : ℕ) (hd : d ∈ D) :
    ∑ e ∈ D, ‖correlation (F d) (F e) a N‖ ≤
      D.card * (C^2 * B^2) + (collisions D d).card * (N * B^2) := by
  have : NeZero d := ⟨(H.pos d hd).ne'⟩
  have hc := (Nat.cast_nonneg _).trans (H.size d hd)
  refine (sum_le_sum (g:=fun e : ℕ => C^2 * B^2 +
    if ¬d.Coprime e then (N:ℝ) * B^2 else 0) ?_).trans_eq ?_
  · intro e he
    have : NeZero e := ⟨(H.pos e he).ne'⟩
    by_cases h : d.Coprime e
    · rw [ite_eq_right (not_not.mpr h),add_zero]
      refine (partial_bound h _ _ (H.centered d hd) (H.bound d hd) (H.bound e he) a N).trans ?_
      rw [sq C]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (H.size d hd) (H.size e he) (Nat.cast_nonneg _) hc) (sq_nonneg _)
    · rw [ite_eq_left h]
      exact (trivial_bound _ _ (H.bound d hd) (H.bound e he) a N).trans
        (le_add_of_nonneg_left (by positivity))
  · rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    rfl

theorem second_moment (H : Controlled D F B C)
    (hs : ∀ d ∈ D, ((collisions D d).card:ℝ) ≤ δ*D.card) (a N : ℕ) :
    energy D F a N ≤ (D.card:ℝ)^2 * B^2 * (C^2+N*δ) := by
  have h0 : 0 ≤ energy D F a N := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg h0,← Complex.norm_real,expand]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (g:=fun _ : ℕ => D.card * (C^2*B^2) + δ*D.card*(N*B^2)) ?_).trans_eq ?_
  · intro d hd
    exact (norm_sum_le _ _).trans ((row H a N d hd).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (hs d hd) (by positivity)) _))
  · rw [sum_const,nsmul_eq_mul]
    ring

#print axioms expand
#print axioms second_moment
end
end FourSelmer.Period

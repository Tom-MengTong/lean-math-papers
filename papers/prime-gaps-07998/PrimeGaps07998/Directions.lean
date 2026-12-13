import Mathlib.NumberTheory.DiophantineApproximation.Basic
import PrimeGaps07998.WeightedLine

/-! A primitive short direction for every ordered frequency pair.
The normalization remains valid for an exactly parallel direction. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real
variable {N K D j i : ℝ}

structure Data (N K D j i : ℝ) : Prop where
  k : 0 < K
  n : 0 < N
  d : K ≤ D
  small : D ≤ N*K
  big : 4 ≤ N*D/K
  jlo : K ≤ j
  jhi : j ≤ 2*K
  ilo : K ≤ i
  ihi : i ≤ 2*K

structure Direction (N K D j i : ℝ) where
  u : ℤ
  v : ℤ
  T : ℝ
  data : Data N K D j i
  up : 0 < u
  cop : IsCoprime u v
  long : √(N*D/K) ≤ 2*T
  first : T*|↑u| ≤ N
  second : T*|j*↑v-i*↑u| ≤ D
  tight : T*|↑u| = N ∨ T*|j*↑v-i*↑u| = D

namespace Data
variable (h : Data N K D j i)
include h

theorem dp : 0 < D := h.k.trans_le h.d
theorem jp : 0 < j := h.k.trans_le h.jlo
theorem root : 2 ≤ √(N*D/K) := by
  rw [Real.le_sqrt (by norm_num) (by linarith [h.big])]
  linarith [h.big]

theorem direction_raw :
    ∃ u v : ℤ, 0 < u ∧ IsCoprime u v ∧
      √(N*D/K)*|↑u| ≤ 2*N ∧ √(N*D/K)*|j*↑v-i*↑u| ≤ 2*D := by
  let R := √(N*K/D)
  let Z := √(N*D/K)
  have hn := h.n
  have hk := h.k
  have hd := h.dp
  have hj := h.jp
  have hr : 1 ≤ R := by
    unfold R;rw [one_le_sqrt,le_div_iff₀ hd,one_mul];exact h.small
  have hp : 0 < R := by linarith
  have hz : 0 < Z := by unfold Z;positivity
  have h₁ : Z*R = N := by
    unfold Z R
    rw [← sqrt_mul (by positivity),show N*D/K*(N*K/D)=N^2 by field_simp,sqrt_sq hn.le]
  have h₂ : Z*K = D*R := by
    apply (mul_right_cancel₀ hp.ne')
    rw [mul_right_comm,h₁,mul_assoc,← sq,show R^2 = N*K/D by unfold R;rw [sq_sqrt (by positivity)],
      mul_div_cancel₀ _ hd.ne']
  obtain ⟨p,he,hm⟩ := Real.exists_rat_abs_sub_le_and_den_le (i/j) (Nat.floor_pos.mpr hr)
  have hp₀ := p.den_pos
  have hp' : 0 < (p.den:ℝ) := by exact_mod_cast hp₀
  refine ⟨(p.den:ℤ),p.num,by exact_mod_cast hp₀,p.isCoprime_num_den.symm,?_,?_⟩
  · push_cast
    rw [abs_of_pos hp']
    have hden : (p.den:ℝ) ≤ R := (Nat.cast_le.mpr hm).trans (Nat.floor_le hp.le)
    exact (mul_le_mul_of_nonneg_left hden hz.le).trans (by linarith)
  · push_cast
    have hdif : |j*p.num-i*p.den| ≤ j/((⌊R⌋₊:ℝ)+1) := by
      have he' : j*p.num-i*p.den = -(i/j-(p:ℝ))*(j*p.den) := by
        rw [Rat.cast_def];field_simp;ring
      rw [he',abs_mul,abs_neg,abs_of_pos (by positivity : 0 < j*p.den)]
      exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ j*p.den)).trans_eq
        (by field_simp)
    refine (mul_le_mul_of_nonneg_left hdif hz.le).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [h₂,mul_le_mul_of_nonneg_left h.jhi hz.le,
      mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one R).le hd.le]

theorem direction : Nonempty (Direction N K D j i) := by
  obtain ⟨u,v,hu,hc,h₁,h₂⟩ := h.direction_raw
  let r := max (|↑u|/N) (|j*↑v-i*↑u|/D)
  have hn := h.n
  have hd := h.dp
  have ha : |↑u|/N ≤ r := le_max_left _ _
  have hb : |j*↑v-i*↑u|/D ≤ r := le_max_right _ _
  have hp : 0 < r := lt_of_lt_of_le (by positivity) ha
  let Z := √(N*D/K)
  have hz : 0 < Z := by unfold Z;linarith [h.root]
  have hm : r ≤ 2/Z := by
    apply max_le
    · rw [div_le_div_iff₀ hn hz];linarith
    · rw [div_le_div_iff₀ hd hz];linarith
  refine ⟨u,v,r⁻¹,h,hu,hc,?_,?_,?_,?_⟩
  · rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_comm];exact (le_div_iff₀ hz).mp hm
  · rw [inv_mul_le_iff₀ hp];exact (div_le_iff₀ hn).mp ha
  · rw [inv_mul_le_iff₀ hp];exact (div_le_iff₀ hd).mp hb
  · rcases max_choice (|↑u|/N) (|j*↑v-i*↑u|/D) with he|he
    · left;rw [← div_eq_inv_mul,div_eq_iff hp.ne',show r = _ from he,mul_div_cancel₀ _ hn.ne']
    · right;rw [← div_eq_inv_mul,div_eq_iff hp.ne',show r = _ from he,mul_div_cancel₀ _ hd.ne']

end Data
end PrimeGaps.Strips

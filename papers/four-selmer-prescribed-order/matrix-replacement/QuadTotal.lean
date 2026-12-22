import QuadCost
import ConicTotal

/-! Both norm pairs. The coordinate ranges absorb fixed factors.
No estimate on the number of compatible classes modulo R is used. -/
open Finset Real
namespace FourSelmer.NormGrid
noncomputable section
variable {Γ Θ : Type} [Fintype Γ] {h : ℕ} {K X Y : ℝ} {L : Finset Θ}
  {Q : Finset ℕ}

theorem group_count (hl : (L.card:ℝ) ≤ cap h 171)
    (lab : Γ → Θ) (z z' d : Γ → ℕ)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 (ceiling h))
    (hz' : ∀ i, z' i ∈ Ioc 0 (ceiling h)) (hd : ∀ i, d i ∈ Ioc 0 (ceiling h))
    (hk : Function.Injective fun i => (lab i,z i,z' i,d i)) :
    (Fintype.card Γ:ℝ) ≤ cap h 414 := by
  have hn : (Fintype.card Γ:ℝ) ≤ L.card * (ceiling h : ℝ)^3 :=
    by exact_mod_cast xy_card lab z z' d hs hz hz' hd hk
  refine hn.trans ((mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceiling_le h) 3)
    (by positivity) (cap_pos _ _).le).trans_eq ?_)
  rw [cap_pow,cap_mul]; norm_num

theorem sum_target (S : Scale X h Q) (hk : K ≤ cap h 1)
    (hc : (Fintype.card Γ:ℝ) ≤ cap h 414)
    (F : Γ → Quad) (hb : ∀ i, (F i).Bounds X h) :
    (∑ i, (F i).target K X) ≤ X^(79/100:ℝ) := by
  have hx := zero_lt_one.trans_le S.large
  have hn := sum_le_sum (s:=univ) fun i _ => (hb i).target_bound hx.le hk
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  have hh := cap_pos h 2410
  refine hn.trans ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [←mul_assoc,cap_mul]
  refine (mul_le_mul_of_nonneg_right (S.cap_X _ (by norm_num))
    (rpow_nonneg hx.le _)).trans ?_
  rw [←rpow_add hx]
  exact rpow_le_rpow_of_exponent_le S.large (by norm_num)

theorem quad_total (S : Scale X h Q) (hh : 1 ≤ h) (hy : X ≤ Y)
    (hp : 0 ≤ K) (hk : K ≤ cap h 1) (hc : (Fintype.card Γ:ℝ) ≤ cap h 414)
    (F : Γ → Quad) (hb : ∀ i, (F i).Bounds X h) :
    (∑ i, ((F i).main K + (F i).err K 1)) ≤ Y * cap h 1700 ∧
    (∑ i, (F i).target K X) ≤ Y * cap h 1700 * X^(-(19/100):ℝ) := by
  have hx := zero_lt_one.trans_le S.large
  have ht := sum_target S hk hc F hb
  have hmain : (∑ i, (F i).main K) ≤ cap h 1221 * X := by
    have hn := sum_le_sum (s:=univ) fun i _ => (hb i).main_bound hx.le hk
    rw [sum_const,card_univ,nsmul_eq_mul] at hn
    refine hn.trans ((mul_le_mul_of_nonneg_right hc (mul_nonneg (cap_pos _ _).le hx.le)).trans_eq ?_)
    rw [←mul_assoc,cap_mul]; norm_num
  have hu : X^(79/100:ℝ) ≤ X := rpow_le_self_of_one_le S.large (by norm_num)
  have hi : 1 ≤ cap h 1221 := one_le_exp_iff.mpr (by positivity)
  constructor
  · rw [sum_add_distrib]
    have he := ((sum_le_sum (s:=univ) fun i _ => Quad.err_unit (F i) S.large hp).trans ht).trans hu
    calc
      _ ≤ cap h 1221 * X + cap h 1221 * X :=
        add_le_add hmain (he.trans (le_mul_of_one_le_left hx.le hi))
      _ = (2 * cap h 1221) * X := by ring
      _ ≤ cap h 1 * cap h 1221 * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_right (cap_two hh) (cap_pos _ _).le)
          hy hx.le (mul_nonneg (cap_pos _ _).le (cap_pos _ _).le)
      _ ≤ _ := by
        rw [cap_mul,mul_comm Y]
        exact mul_le_mul_of_nonneg_right (cap_mono h (by norm_num)) (hx.le.trans hy)
  · have h1 : 1 ≤ cap h 1700 := one_le_exp_iff.mpr (by positivity)
    refine ht.trans ?_
    calc
      _ ≤ X^(1+(-(19/100)):ℝ) := rpow_le_rpow_of_exponent_le S.large (by norm_num)
      _ = X * X^(-(19/100):ℝ) := by rw [rpow_add hx,rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hy.trans (le_mul_of_one_le_right (hx.le.trans hy) h1)) (by positivity)

#print axioms sum_target
#print axioms quad_total
end
end FourSelmer.NormGrid

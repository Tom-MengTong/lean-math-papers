import NQCoefficient

/-! Simultaneous estimates of all squarefree cell counts. -/
open Finset Real
noncomputable section
namespace FourSelmer.Sieve

variable {B M : ℕ} {F : ℕ → Prop}

lemma per_divisor (R : Rule B M F) (H : ℕ) {a e : ℕ} (ha : 0 < a) (he : 0 < e) :
    |term B e * block F (H/a/e^2) -
      (term B e / (e:ℝ)^2) * H * (density M F/a)| ≤ M+1 := by
  have x := block_div R H (mul_pos ha (pow_pos he 2))
  rw [Nat.div_div_eq_div_mul]
  have z : (term B e / (e:ℝ)^2) * H * (density M F/a) =
      term B e * ((H:ℝ)/(↑(a*e^2:ℕ):ℝ)*density M F) := by
    push_cast
    ring
  rw [z,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (term_norm B e)).trans x

lemma natroot (H : ℕ) : (H.sqrt:ℝ) ≤ √(H:ℝ) := by
  exact le_sqrt_of_sq_le (by rw [sq];exact_mod_cast Nat.sqrt_le H)

theorem estimate (R : Rule B M F) (H : ℕ) {a : ℕ} (ha : 0 < a) :
    |((sift F (H/a)).card:ℝ) - coefficient B H * H * (density M F/a)|
      ≤ (M+1:ℝ)*√(H:ℝ) := by
  rw [expansion R (Nat.div_le_self H a),coefficient,sum_mul,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have v := sum_le_card_nsmul (box H.sqrt)
    (fun e => |term B e * block F (H/a/e^2) -
      (term B e / (e:ℝ)^2) * H * (density M F/a)|)
    ((M:ℝ)+1) (fun e h => per_divisor R H ha (box_mem.mp h).1)
  refine v.trans ?_
  rw [card_box,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (natroot H) (by positivity)

/-- A useful non-asymptotic lower bound for a denominator. -/
lemma free_lower (H : ℕ) : (H:ℝ)/4 ≤ (free H).card := by
  by_cases h : 0 < H
  · have F : Rule 1 1 (fun _ => True) := ⟨by decide,fun _ _ _ => Iff.rfl,
      by intro e n;simp⟩
    have v := expansion F (le_refl H)
    have u (N : ℕ) : block (fun _ => True) N = N := by simp [block_sum]
    simp only [sift,filter_true,u] at v
    let f (e : ℕ) := term 1 e * ((H/e^2:ℕ):ℝ)
    have b : (free H).card = ∑ e ∈ box H.sqrt, f e := v
    have t (e : ℕ) (he : e ∈ box H.sqrt) :
        (if e=1 then (2:ℝ)*H else 0) - (H:ℝ)*(1/(e:ℝ)^2) ≤ f e := by
      unfold f
      by_cases p : e=1
      · simp [p,term_one];linarith
      rw [ite_eq_right p,zero_sub]
      have d := (round_div H (pow_pos (box_mem.mp he).1 2)).1
      rw [sub_nonneg, Nat.cast_pow] at d
      have m := mul_le_mul_of_nonneg_right (abs_le.mp (term_norm 1 e)).1
        (Nat.cast_nonneg (α:=ℝ) (H/e^2))
      rw [mul_one_div]
      linarith
    have l := sum_le_sum t
    have bz : 1 ∈ box H.sqrt := box_mem.mpr ⟨by decide,Nat.sqrt_pos.mpr h⟩
    rw [sum_sub_distrib,←mul_sum] at l
    simp only [sum_ite_eq',bz,↓reduceIte] at l
    have z : (∑ e ∈ box H.sqrt, 1/(e:ℝ)^2) ≤ 7/4 := by
      have y := tail_squares (by decide : 0<2) H.sqrt
      refine le_trans (sum_le_sum_of_subset_of_nonneg
        (show box H.sqrt ⊆ Icc 1 2 ∪ Icc (2+1) H.sqrt by
          intro i;simp only [box,mem_Icc,mem_union];omega)
        (fun _ _ _ => by positivity)) ?_
      rw [sum_union (by rw [Finset.disjoint_left];simp only[mem_Icc];omega),
        sum_Icc_succ_top (a:=1) (b:=1) (by omega)]
      norm_num at y ⊢
      linarith
    rw [b]
    linarith [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) H)]
  simp [show H=0 by omega]

#print axioms estimate
#print axioms free_lower
end FourSelmer.Sieve

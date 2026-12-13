import PrimeGaps07998.SaddlePhase

/-! The reciprocal sum over the complete supporting interval, with a
first difference test valid on every contiguous part. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Saddle
open Finset Osc Real

def support (Q : ℝ) := Icc ⌈Q/2⌉ ⌊5*Q/2⌋
def full (Q X : ℝ) := ∑ q ∈ support Q, value Q X q
def speed (X : ℝ) (q : ℤ) := X / ((q:ℝ)*((q:ℝ)+1))

def interval (S : Finset ℤ) : Prop := ∀ a ∈ S, ∀ b ∈ S, Icc a b ⊆ S

variable {Q X d : ℝ} {q u v : ℤ} {S : Finset ℤ}

theorem in_support : q ∈ support Q ↔ Q/2 ≤ q ∧ (q:ℝ) ≤ 5*Q/2 := by
  rw [support,mem_Icc,Int.ceil_le,Int.le_floor]

theorem out_support (hq : 0 < Q) (hp : q ∉ support Q) :
    value Q X q = 0 := by
  rw [in_support] at hp
  rw [value,tent_zero hq (by rcases not_and_or.mp hp with hh|hh
                             · exact .inl (le_of_not_ge hh)
                             · exact .inr (le_of_not_ge hh)),Complex.ofReal_zero,zero_mul]

theorem contiguous : interval (support Q) :=
  fun _ ha _ hb => Icc_subset_Icc (mem_Icc.mp ha).1 (mem_Icc.mp hb).2

theorem speed_mono (hx : 0 ≤ X) (hu : 0 < (u:ℝ)) (huv : u ≤ v) :
    speed X v ≤ speed X u := by
  have hv := Int.cast_le (R := ℝ) |>.mpr huv
  unfold speed;gcongr;linarith

theorem weight_mass (hq : 0 < Q) (hu : u ∈ support Q) (hv : v ∈ support Q) (huv : u ≤ v) :
    mass (fun q => (tent Q q:ℂ)) u v ≤ 3 := by
  have hh (i : ℤ) : ‖(tent Q i:ℂ)-tent Q ↑(i+1)‖ ≤ 1/Q := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    refine (tent_lip hq _ _).trans_eq ?_
    push_cast;rw [sub_add_cancel_left,abs_neg,abs_one]
  unfold mass
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tent_nn _ _)]
  refine (add_le_add (tent_le _ _) (sum_le_sum fun i _ => hh i)).trans ?_
  rw [sum_const,nsmul_eq_mul,Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  rw [← mul_div_assoc]
  have ht : ((v:ℝ)-u)*1/Q ≤ 2 := by
    rw [div_le_iff₀ hq];linarith [in_support.mp hu,in_support.mp hv]
  linarith

theorem first_bound (hq : 0 < Q) (hx : 0 ≤ X) (hd : 0 < d) (k : ℤ) (hs : S ⊆ support Q)
    (hi : interval S) (hg : ∀ n ∈ S, d ≤ k - speed X n ∧ k - speed X n ≤ 1-d) :
    ‖∑ n ∈ S, value Q X n‖ ≤ 18/d := by
  rcases S.eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,norm_zero];positivity
  let a := S.min' he
  let b := S.max' he
  have ha : a ∈ S := S.min'_mem he
  have hb : b ∈ S := S.max'_mem he
  have hab : a ≤ b := S.min'_le _ hb
  have hsub := hi a ha b hb
  have heq : S = Icc a b := subset_antisymm (fun i h => mem_Icc.mpr ⟨S.min'_le i h,S.le_max' i h⟩) hsub
  let f := fun n : ℤ => X/(n:ℝ)
  have hp (n : ℤ) (hn : n ∈ S) : 0 < (n:ℝ) := by linarith [in_support.mp (hs hn)]
  have hid (n : ℤ) (hn : n ∈ S) : step f (-k) n = k - speed X n := by
    have h := hp n hn
    unfold step f speed;push_cast;field_simp;ring
  have hh (j : ℤ) (hj : j ∈ Icc a b) : ‖segment f a j‖ ≤ 6/d := by
    have sub : Icc a j ⊆ S := (Icc_subset_Icc_right (mem_Icc.mp hj).2).trans hsub
    refine kusmin f (-k) hd (fun i ih => ?_) (fun i ih => ?_)
    · rw [hid i (sub ih)];exact hg i (sub ih)
    · have hi₁ := sub (Ico_subset_Icc_self ih)
      have hi₂ : i+1 ∈ S := sub (by simp only [mem_Ico,mem_Icc] at *;omega)
      rw [hid i hi₁,hid _ hi₂]
      exact sub_le_sub_left (speed_mono hx (hp i hi₁) (by omega)) _
  rw [heq]
  refine (weighted_bound (fun q => (tent Q q:ℂ)) f hab hh).trans ?_
  exact (mul_le_mul_of_nonneg_right (weight_mass hq (hs ha) (hs hb) hab)
    (by positivity : 0 ≤ 6/d)).trans_eq (by ring)

theorem denom_bounds (hq : 2 ≤ Q) (hn : q ∈ support Q) :
    Q^2/4 ≤ (q:ℝ)*(q+1) ∧ (q:ℝ)*(q+1) ≤ 9*Q^2 := by
  obtain ⟨hl,hu⟩ := in_support.mp hn
  have hp : 0 ≤ (q:ℝ) := by linarith
  constructor
  · nlinarith [mul_nonneg hp (by linarith : (0:ℝ) ≤ 1)]
  · have he : (q:ℝ)*(q+1) ≤ (3*Q)*(3*Q) := by gcongr <;> linarith
    linarith

theorem full_small (hq : 2 ≤ Q) (hx : 0 < X) (hu : X ≤ Q^2/8) :
    ‖full Q X‖ ≤ 162*Q^2/X := by
  have h : 0 < Q := by linarith
  have hd : 0 < X/(9*Q^2) := by positivity
  refine (first_bound h hx.le hd 1 (Subset.refl _) contiguous ?_).trans_eq (by field_simp;ring)
  intro n hn
  have hb := denom_bounds hq hn
  have hp : 0 < (n:ℝ)*(n+1) := lt_of_lt_of_le (by positivity) hb.1
  have hl : X/(9*Q^2) ≤ speed X n := div_le_div_of_nonneg_left hx.le hp hb.2
  have hh : speed X n ≤ 1/2 := by unfold speed;rw [div_le_iff₀ hp];linarith
  push_cast;constructor <;> linarith
end PrimeGaps.Saddle

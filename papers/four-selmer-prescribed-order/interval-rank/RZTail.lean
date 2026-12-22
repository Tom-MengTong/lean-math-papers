import RZPeriod

/-! Both signs of the exponential moment use the same local bound.
The interval may be larger than the prime sample. -/
open Finset Real FourSelmer.Diag
noncomputable section
namespace FourSelmer.Diag.Window

variable {S : Finset ℕ} {E : Mask} {Y h : ℕ}

def rare (Y : ℕ) (S : Finset ℕ) (E : Mask) (z a : ℝ) :=
  (range Y).filter fun i => a ≤ z * score S E i

lemma upwards (Y : ℕ) (z a : ℝ) (h : DenseMask S E) :
    ((rare Y S E z a).card:ℝ) ≤
      (((S.card:ℝ)+1)*exp (S.card*z^2/2-a)) * (Y + (modulus S:ℝ)) := by
  rw [exp_sub,←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _)]
  apply le_trans _ (on_range Y z h)
  rw [←nsmul_eq_mul,←sum_const]
  refine (sum_le_sum (fun i hi => exp_le_exp.mpr (mem_filter.mp hi).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)

def far (Y h : ℕ) (S : Finset ℕ) (E : Mask) :=
  (range Y).filter fun i => √(h:ℝ)*√(√(h:ℝ)) ≤ |((side S E i).card:ℝ) - h|

theorem tails (Y : ℕ) (p : 0 < h) (n : S.card = 2*h) (d : DenseMask S E) :
    ((far Y h S E).card : ℝ) ≤ 2 * ((2*(h:ℝ)+1)*exp (-√(h:ℝ))) * (Y + (modulus S:ℝ)) := by
  let z := (√(√(h:ℝ)))⁻¹
  let a := 2*√(h:ℝ)
  have q : 0 < z := by unfold z; positivity
  have k : (S.card:ℝ) = 2*h := by exact_mod_cast n
  have s : far Y h S E ⊆ rare Y S E z a ∪ rare Y S E (-z) a := by
    intro i hi
    obtain ⟨t,u⟩ := mem_filter.mp hi
    have b : a ≤ |z*score S E i| := by
      rw [score,k,show 2*((side S E i).card:ℝ)-2*h = 2*((side S E i).card-h) by ring,
        abs_mul,abs_mul,abs_of_pos q,abs_of_pos (by norm_num: (0:ℝ)<2)]
      have eq : a = z*(2*(√(h:ℝ)*√(√(h:ℝ)))) := by
        dsimp [a,z]
        have : 0 < √(√(h:ℝ)) := by positivity
        field_simp
      rw [eq]
      gcongr
    rcases le_abs.mp b with v | v
    · exact mem_union_left _ (mem_filter.mpr ⟨t,v⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨t,by rwa [neg_mul]⟩)
  have w : (S.card:ℝ)*z^2/2-a = -√(h:ℝ) := by
    unfold z a
    rw [k,inv_pow,sq_sqrt (by positivity)]
    have v : (0:ℝ) < √(h:ℝ) := by positivity
    have j := sq_sqrt (by positivity : 0 ≤ (h:ℝ))
    field_simp
    nlinarith
  have l := (card_le_card s).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr l).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (upwards Y z a d) (upwards Y (-z) a d)).trans_eq ?_
  rw [neg_sq,w,k]
  ring

#print axioms tails
end FourSelmer.Diag.Window

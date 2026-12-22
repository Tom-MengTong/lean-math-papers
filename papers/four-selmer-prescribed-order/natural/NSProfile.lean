import NSDefect
import NSRatio

/-! The limiting law of k = m - j. Uniformity in the event is essential:
the endpoint k=m moves with the order. -/
open Real Finset Filter Topology FourSelmer.Flip
noncomputable section
open scoped Classical
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

def profilePart (S : Set ℕ) := ∑' k, if k ∈ S then profile k else 0
def limitLaw (S : Set ℕ) := profilePart S / profilePart Set.univ

lemma profile_nn (S : Set ℕ) (k : ℕ) :
    0 ≤ if k ∈ S then profile k else 0 := by
  split
  · exact (profile_bounds _).1
  exact le_rfl

lemma profile_sum (S : Set ℕ) :
    Summable (fun k => if k ∈ S then profile k else 0) := by
  refine Summable.of_nonneg_of_le (profile_nn S) ?_
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ q) (by norm_num : q < 1)).mul_left 4)
  intro k
  refine le_trans ?_ ((profile_bounds k).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k)) (by norm_num)))
  split
  · exact le_rfl
  exact (profile_bounds _).1

lemma profile_total : 1 ≤ profilePart Set.univ := by
  have e := (profile_sum Set.univ).le_tsum 0 (fun j _ => profile_nn _ j)
  simpa only [Set.mem_univ,↓reduceIte, profilePart,profile,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow,pow_zero, E,range_zero,prod_empty,Rat.cast_one,div_one]
    using e

lemma profile_point (k : ℕ) : profilePart {k} = profile k := by
  simp [profilePart]

lemma limit_bounds (S : Set ℕ) : limitLaw S ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 < profilePart Set.univ := zero_lt_one.trans_le profile_total
  refine ⟨div_nonneg (tsum_nonneg (profile_nn _)) h.le,
    (div_le_iff₀ h).mpr ?_⟩
  rw [one_mul]
  refine (profile_sum S).tsum_le_tsum ?_ (profile_sum Set.univ)
  intro k
  simp only [Set.mem_univ,↓reduceIte]
  split
  · exact le_rfl
  exact (profile_bounds _).1

lemma padded_zero (m : ℕ) (S : Set ℕ) (k : ℕ) (hk : k ∉ range (m+1)) :
    (if k ∈ S then padded m k else 0) = 0 := by
  rw [mem_range] at hk
  simp [padded,show ¬k ≤ m by omega]

lemma padded_total (m : ℕ) (S : Set ℕ) :
    (∑' k, if k ∈ S then padded m k else 0) = prodLimit D * part m S := by
  rw [tsum_eq_sum (padded_zero m S),part,mul_sum]
  refine sum_congr rfl (fun k hk => ?_)
  rw [mem_range] at hk
  rw [padded,ite_eq_left (show k ≤ m by omega)]
  split <;> simp

lemma part_error (m : ℕ) (S : Set ℕ) :
    |prodLimit D * part m S - profilePart S| ≤ 64*q^m := by
  rw [abs_sub_comm,←padded_total,profilePart,←(profile_sum S).tsum_sub
    (summable_of_ne_finset_zero (padded_zero m S))]
  have a : ∀ k, 0 ≤ (if k ∈ S then profile k else 0) - (if k ∈ S then padded m k else 0) := by
    intro k;split
    · exact (defect m k).1
    simp
  rw [abs_of_nonneg (tsum_nonneg a)]
  refine Real.tsum_le_of_sum_range_le a (fun n => ?_)
  calc
    _ ≤ ∑ k ∈ range n, 32*q^m*q^k := by
      refine sum_le_sum (fun k _ => ?_)
      split
      · exact (defect m k).2
      rw [sub_zero];positivity
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (geo_sum (range n))
        (show 0 ≤ 32*q^m by positivity)]

lemma not_far (m : ℕ) (S : Set ℕ) : |predict m S - limitLaw S| ≤ 128*q^m := by
  by_cases e : 64*q^m < profilePart Set.univ
  · have t := part_error m Set.univ
    rw [part_all] at t
    have p : 0 < prodLimit D := by linarith [D_bounds.2.1]
    have l := (change (mul_nonneg p.le (part_bounds m S).1)
      (mul_le_mul_of_nonneg_left (part_bounds m S).2 p.le) e t (part_error m S)).2
    rw [mul_div_mul_left _ _ p.ne'] at l
    exact l.trans ((div_le_self (by positivity) profile_total).trans_eq (by ring))
  · have g := profile_total
    have a := predict_bounds m S
    have b := limit_bounds S
    exact abs_le.mpr (by constructor <;> linarith only [a.1,a.2,b.1,b.2,g,not_lt.mp e])

#print axioms profile_total
#print axioms not_far
end FourSelmer.Natural

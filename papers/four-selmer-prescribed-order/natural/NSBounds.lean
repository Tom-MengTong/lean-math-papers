import NSWeight
open Real Finset FourSelmer.Flip FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

def part (m : ℕ) (U : Set ℕ) :=
  ∑ k ∈ range (m+1), if k ∈ U then weight m k else 0

def predict (m : ℕ) (U : Set ℕ) := part m U / normal m

lemma part_all (m : ℕ) : part m Set.univ = normal m := by simp [normal,part]

lemma part_point {k m : ℕ} (h : k ≤ m) : part m {k} = weight m k := by
  simp [part,Nat.lt_succ_of_le h]

lemma part_bounds (m : ℕ) (U : Set ℕ) :
    0 ≤ part m U ∧ part m U ≤ normal m := by
  constructor
  · refine sum_nonneg (fun k _ => ?_)
    split
    · exact (w_pos m k).le
    exact le_rfl
  · unfold part normal
    exact sum_le_sum fun k _ => by split;exact le_rfl;exact (w_pos m k).le

lemma geo_sum (S : Finset ℕ) : ∑ k ∈ S, q^k ≤ 2 := by
  have t := summable_geometric_of_lt_one (by norm_num : 0 ≤ q) (by norm_num : q < 1)
  exact (t.sum_le_tsum S (fun k _ => by positivity)).trans_eq (by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)];norm_num)

lemma geo_bound (m k : ℕ) : weight m k ≤ 16*q^k := by
  exact (w_bounds m k).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) k)) (by norm_num))

lemma norm_bounds (m : ℕ) : 1 ≤ normal m ∧ normal m ≤ 32 := by
  constructor
  · have a := (w_bounds m 0).1
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,pow_zero] at a
    exact a.trans ((part_point (Nat.zero_le m)).symm.le.trans (part_bounds _ _).2)
  · unfold normal
    refine (sum_le_sum fun k _ => geo_bound m k).trans ?_
    rw [←mul_sum]
    linarith only [geo_sum (range (m+1))]

lemma normal_pos (m : ℕ) : 0 < normal m := zero_lt_one.trans_le (norm_bounds m).1

lemma predict_bounds (m : ℕ) (U : Set ℕ) :
    predict m U ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (part_bounds _ _).1 (normal_pos _).le,
    (div_le_iff₀ (normal_pos _)).mpr (by rw [one_mul];exact (part_bounds _ _).2)⟩

lemma elementary (m : ℕ) :
    q^(m^2)/32 ≤ predict m {m} ∧ predict m {m} ≤ 16*q^(m^2) := by
  rw [predict,part_point (le_refl _)]
  exact ⟨(div_le_div_of_nonneg_left (by positivity) (normal_pos m) (norm_bounds m).2).trans
      (div_le_div_of_nonneg_right (w_bounds m m).1 (normal_pos m).le),
    (div_le_self (w_pos _ _).le (norm_bounds _).1).trans (w_bounds _ _).2⟩

#print axioms norm_bounds
#print axioms elementary
end FourSelmer.Natural

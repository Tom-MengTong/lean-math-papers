import NSRate

/-! A separating event: small j means large k in integer order, but
it has nearly full mass in the sparse-twist experiment. -/
open Real Filter Topology Finset FourSelmer.Flip
noncomputable section
open scoped Classical
namespace FourSelmer.Natural
local notation "q" => ((2:ℝ)⁻¹)

def tiny (m : ℕ) := q^((m:ℝ)^2/16)
def low (m : ℕ) : Set ℕ := {j | 2*j ≤ m}
def reverseEvent (m : ℕ) (S : Set ℕ) := {k | m-k ∈ S}
def byJ (P : Measure) (m : ℕ) (S : Set ℕ) := conditional P m (reverseEvent m S)

lemma tiny_pos (m : ℕ) : 0 < tiny m := by unfold tiny;positivity

lemma tiny_zero : Tendsto tiny atTop (𝓝 0) := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)^2/16) atTop atTop :=
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).atTop_div_const (by norm_num)
  exact (tendsto_rpow_atTop_of_base_lt_one q (by norm_num) (by norm_num : q < 1)).comp t

lemma tail_exponent {i j m : ℕ} (h : (m:ℝ)^2/16+j ≤ (i:ℝ)) :
    q^i ≤ tiny m * q^j := by
  have b := rpow_le_rpow_of_exponent_ge (by norm_num : 0 < q) (by norm_num) h
  rwa [rpow_natCast,rpow_add (by norm_num : 0 < q),rpow_natCast] at b

lemma weight_tail {k m : ℕ} (hm : 10 ≤ m) (h : m ≤ 2*k) :
    weight m k ≤ 16*tiny m*q^k := by
  have x : (m:ℝ) ≤ 2*k := by exact_mod_cast h
  have z : 5 ≤ (k:ℝ) := by exact_mod_cast (show 5 ≤ k by omega)
  have l : (m:ℝ)^2/16+k ≤ ((k^2:ℕ):ℝ) := by
    push_cast
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) x 2]
  rw [mul_assoc]
  exact (w_bounds m k).2.trans (mul_le_mul_of_nonneg_left (tail_exponent l) (by norm_num))

lemma escape {m : ℕ} (hm : 10 ≤ m) :
    predict m (reverseEvent m (low m)) ≤ 32*tiny m := by
  refine (div_le_self (part_bounds _ _).1 (norm_bounds _).1).trans ?_
  unfold part
  calc
    _ ≤ ∑ k ∈ range (m+1), 16*tiny m*q^k := by
      refine sum_le_sum (fun k _ => ?_)
      split
      · rename_i h
        change 2*(m-k) ≤ m at h
        exact weight_tail hm (by omega)
      have := tiny_pos m
      positivity
    _ ≤ _ := by
      rw [←mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (geo_sum (range (m+1))) (tiny_pos m).le]

lemma inside_natural {P : Measure} {m : ℕ} {e : ℝ} (L : OrderLaw P m e) (hm : 10 ≤ m) :
    byJ P m (low m) ≤ 32*tiny m + 16*risk m e := by
  unfold byJ
  linarith only [escape hm,(abs_le.mp (L.estimate (reverseEvent m (low m)))).2]

lemma opposite {j m : ℕ} (hm : 10 ≤ m) (h : m < 2*j) :
    mu j ≤ 8*tiny m*q^j := by
  have x : (m:ℝ) < 2*j := by exact_mod_cast h
  have z : 6 ≤ (j:ℝ) := by exact_mod_cast (show 6 ≤ j by omega)
  have l : (m:ℝ)^2/16+j ≤ (j.choose 2:ℝ) := by
    rw [Nat.cast_choose_two]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) x.le 2]
  linarith only [mu_tail j,tail_exponent l]

lemma outside_limit {m : ℕ} (hm : 10 ≤ m) :
    1-16*tiny m ≤ ∑ j ∈ range (m/2+1), mu j := by
  let S := range (m/2+1)
  have a := ((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ q)
    (by norm_num : q < 1)).mul_left (8*tiny m))
  have b : HasSum (fun j => if j ∈ S then mu j else 0) (∑ j ∈ S, mu j) := by
    apply HasSum.congr_fun (hasSum_sum (s:=S) (f:=fun i j => if j=i then mu i else 0)
      (fun i _ => hasSum_ite_eq i (mu i)))
    intro j
    simp
  have u := mu_mass.summable.tsum_le_tsum (g:=fun j => (if j ∈ S then mu j else 0) + 8*tiny m*q^j) (fun j => by
    split
    · exact le_add_of_nonneg_right (by have := tiny_pos m; positivity)
    · rename_i h
      simp only [S,mem_range] at h
      rw [zero_add]
      exact opposite hm (by omega)) (b.add a).summable
  rw [mu_mass.tsum_eq,(b.add a).tsum_eq] at u
  change 1-16*tiny m ≤ ∑ j ∈ S, mu j
  linarith only [u]

#print axioms inside_natural
#print axioms outside_limit
#print axioms tiny_zero
end FourSelmer.Natural

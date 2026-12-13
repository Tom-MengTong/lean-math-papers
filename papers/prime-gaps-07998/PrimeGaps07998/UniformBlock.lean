import PrimeGaps07998.SmallBox

/-!
# A uniform bound for signed double floors, including all jump errors

The constant does not depend on u, the endpoints, the two weight
sequences, their supports or the cutoff. In applications u = τ/4.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Ratios Real Finset

variable {A R L u Y Z B D : ℝ} {s : Finset ℕ} {a b : ℤ}
  {W : ℤ → ℂ} {V : ℕ → ℂ}

def boundConstant : ℝ := 320000 + 9600000*SmallDiv.C 0.001
def uniform (L u : ℝ) := boundConstant*L^2*exp ((1-2*u)*L)

theorem constant_lower : 320000 ≤ boundConstant :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (SmallDiv.C_pos (by norm_num)).le)

theorem uniform_floor (hl : 4 ≤ L) (hu : u ≤ 1/400) :
    4*exp (0.98*L) ≤ uniform L u := by
  refine mul_le_mul ?_ (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_nonneg (le_trans (by norm_num) constant_lower) (sq_nonneg L))
  · exact (le_trans (by norm_num) constant_lower).trans
      (le_mul_of_one_le_right (by linarith [constant_lower]) (one_le_pow₀ (by linarith)))
  · nlinarith

theorem uniform_nn (L u : ℝ) : 0 ≤ uniform L u :=
  mul_nonneg (mul_nonneg (le_trans (by norm_num) constant_lower) (sq_nonneg _)) (exp_pos _).le

theorem prices (hl : 4 ≤ L) (hu : u ≤ 1/400) (hy : exp L^2/2 ≤ Y)
    (hyz : Y ≤ Z) (hz : Z ≤ 2*exp L^2)
    {P : ℝ} (hp : 1 ≤ P) (hP : P ≤ exp ((5/4)*L)) (hw : exp (0.98*L) ≤ P) :
    let J := ⌊P / exp (0.98*L)⌋₊
    spectral J (exp L) (exp (u*L)) + SmallDiv.C 0.001 * exp (0.001*(2*L)) *
      (cost J P Y + cost J P Z) ≤ uniform L u := by
  have hl' : 1 ≤ L := by linarith
  have hj := (range_gates hl' hp hP le_rfl hw).1
  have hf : exp L/exp (u*L)^2 = exp ((1-2*u)*L) := by
    rw [← exp_nat_mul,← exp_sub]
    push_cast
    ring_nf
  have hsp := spectral_le hl' hj.1 hj.2 (exp (u*L))
  rw [hf] at hsp
  have hcost := add_le_add (endpoint_price hl' hp hP le_rfl hw hy (hyz.trans hz))
    (endpoint_price hl' hp hP le_rfl hw (hy.trans hyz) hz)
  have hC := SmallDiv.C_pos (by norm_num : (0:ℝ) < 0.001)
  dsimp only
  refine (add_le_add hsp (mul_le_mul_of_nonneg_left hcost
    (by positivity : 0 ≤ SmallDiv.C 0.001 * exp (0.001*(2*L))))).trans ?_
  unfold uniform boundConstant
  rw [add_mul,add_mul]
  refine add_le_add_right ?_ _
  calc
    _ = 9600000*SmallDiv.C 0.001 * L * (exp (0.001*(2*L)) * exp (0.98*L)) := by ring
    _ ≤ _ := by
      rw [← exp_add]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : L ≤ L^2) (by positivity))
        (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le (by positivity)

set_option maxHeartbeats 450000 in
theorem uniform_block (h : Side s R) (row : Row A a b) (hl : 4 ≤ L)
    (hy : exp L^2/2 ≤ Y) (hyz : Y ≤ Z) (hz : Z ≤ 2*exp L^2) (hlen : Z-Y ≤ exp L)
    (hu : u ≤ 1/400) (hs : Size A R (exp (u*L)) (exp L)) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ s, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc a b, ‖W n‖ ≤ D)
    (hp : ∀ x ∈ Icc a b ×ˢ s, product x ∈ span (A*R)) :
    ‖floors Y Z W V a b s‖ ≤ B*D*uniform L u := by
  have hp' := one_le_mul_of_one_le_of_one_le row.pos h.pos
  have hu' := product_bound row.pos h.pos hs
  rcases le_total (A*R) (exp (0.98*L)) with hm|hm
  · have hy' : 0 ≤ Y := le_trans (by positivity) hy
    refine (floors_trivial h row hy' (hy'.trans hyz) hb hd hv hw).trans ?_
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4)).trans
      (uniform_floor hl hu)) (by positivity)
  · have hc := span_charge hl hp' hu' (by norm_num : (0:ℝ) < 0.001)
    have hj := (cut_bounds (exp_pos _) hm).1
    refine (bilinear_floor h row (exp_pos _) hy hyz hz hlen hs hb hd hv hw hp hc hj).trans ?_
    exact mul_le_mul_of_nonneg_left (prices hl hu hy hyz hz hp' hu' hm) (by positivity)

end PrimeGaps.Fejer

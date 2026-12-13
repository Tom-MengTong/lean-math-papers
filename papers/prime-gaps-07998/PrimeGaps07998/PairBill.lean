import PrimeGaps07998.ReciprocalPair

/-! Uniform summation of the second derivative estimate inside the
actual ratio bins, with equality of the fractions charged separately. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset Real

def tail (A Γ D : ℝ) :=
  2880 * (√Γ*D*√D + A*√D/√Γ)
def total (K R A Γ w : ℝ) :=
  24*A*(K*R)*(1+log (2*K)) + 4*(K*R)*tail A Γ (4*w*(K*R))

variable {K R A X Γ D w : ℝ} {U V : Finset Pair} {x : Pair} {a b : ℤ}

theorem Box.off_bound (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hx : x ∈ U) (hD : 0 ≤ D) (hv : V ⊆ U)
    (hd : ∀ y ∈ V, 0 < dist x y ∧ dist x y ≤ D) :
    ∑ y ∈ V, pairCost X a b x y ≤ tail A Γ D := by
  have hi : ∀ y ∈ V, y.1 ≤ 2*x.1 := fun _ hy => h.same hx (hv hy)
  have h1 := positive_count (h.fst_pos hx) hi hD hd
  have h2 := positive_inverse (h.fst_pos hx) hi hD hd
  have h3 := hr.pos
  calc
    _ ≤ ∑ y ∈ V, (480 * √Γ * √D + (240*A/√Γ) * (1/√(dist x y))) := by
      refine sum_le_sum fun y hy =>
        (h.pair_bound hr hg hΓ hx (hv hy) (hd _ hy).1).trans ?_
      exact add_le_add_left (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (hd _ hy).2)
        (by positivity)) _
    _ ≤ 6*D*(480*√Γ*√D)+(240*A/√Γ)*(12*√D) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by unfold tail; ring

theorem Box.bin_bound (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hx : x ∈ U) (hw : 0 < w) :
    (∑ y ∈ binSet U K R w x, pairCost X a b x y) ≤
      6*A*g x + tail A Γ (4*w*(K*R)) := by
  have hv : binSet U K R w x ⊆ U := filter_subset _ _
  have hk := h.k
  have hR := h.r
  have hA := hr.pos
  rw [← sum_filter_add_sum_filter_not _ (fun y => det x y = 0)]
  refine add_le_add ?_ (h.off_bound hr hg hΓ hx (by positivity)
    (Subset.trans (filter_subset _ _) hv) (fun _ hy => (h.off_maps hw hx hy).2))
  have hn : (((binSet U K R w x).filter (fun y => det x y = 0)).card:ℝ) ≤ 3*g x :=
    by exact_mod_cast h.zero_count hx _ hv
  refine (sum_le_sum (fun y _ => hr.trivial X x y)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 2*A)).trans_eq (by ring)

theorem Box.total_bound (h : Box U K R) (hr : Row A a b) (hg : 0 < Γ)
    (hΓ : |X| = Γ*A*R^2) (hw : 0 < w) :
    (∑ x ∈ U, ∑ y ∈ binSet U K R w x, pairCost X a b x y) ≤ total K R A Γ w := by
  have hA := hr.pos
  have hK := h.k
  have hR := h.r
  refine (sum_le_sum (fun _ hx => h.bin_bound hr hg hΓ hx hw)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,total]
  have hv : 0 ≤ tail A Γ (4*w*(K*R)) := by unfold tail;positivity
  exact add_le_add ((mul_le_mul_of_nonneg_left h.gcd_mass (by positivity : 0 ≤ 6*A)).trans_eq
    (by ring)) (mul_le_mul_of_nonneg_right (h.bound_card.trans_eq (by ring)) hv)

end PrimeGaps.Ratios

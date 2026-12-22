import ConicBlock
import ConicBoxFourier

/-! Finite error estimate in a single residue class. There is no
asymptotic parameter here, and the two lengths are arbitrary. -/
open Finset
namespace FourSelmer.Conic
noncomputable section
variable {m : ℕ} [NeZero m]

def zeros (A b : ℤ) (m : ℕ) [NeZero m] := ∑ z : Pair m, psi A b z
def mult (m : ℕ) : ℝ := 2^m.primeFactors.card

def scaledErr (m : ℕ) (L : ℝ) :=
  m.divisors.card * (mult m * Real.sqrt m * ((budget m)^2 + L*budget m))

theorem zeros_le (ho : Odd m) (hs : Squarefree m) (A b : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m)) :
    ‖zeros A b m‖ ≤ mult m * m := by
  rw [zeros,← coeff_origin A b (1:ZMod m)]
  have he := bound ho hs A b 0 0 hA hb 1 isUnit_one
  simpa [coeff,mult,content, Real.sqrt_mul_self] using he

theorem term_le (ho : Odd m) (hs : Squarefree m) (A b : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m))
    (x : Pair m) {t : ZMod m} (ht : IsUnit t) (N K : ℕ) (w : Pair m) :
    ‖term A b x t N K w‖ ≤
      mult m * Real.sqrt m * (Real.sqrt (scale w) * cost N K w) := by
  have h : ‖coeff A b t w‖ ≤ mult m * (Real.sqrt m * Real.sqrt (scale w)) := by
    have hx := bound ho hs A b w.1.val w.2.val hA hb t ht
    rw [Real.sqrt_mul (by positivity)] at hx
    exact hx
  simp only [term,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one,arc_neg]
  rw [← mul_assoc (mult m * Real.sqrt m), mul_assoc (mult m)]
  exact mul_le_mul_of_nonneg_right h (show 0 ≤ cost N K w by unfold cost; positivity)

theorem fibre_bound (N K : ℕ) :
    (∑ w ∈ univ.erase (0:Pair m), Real.sqrt (scale w) * cost N K w) ≤
      (m.divisors.card:ℝ) * ((budget m)^2 + ((N:ℝ)+K)*budget m) := by
  have hm (w : Pair m) (_ : w ∈ univ.erase (0:Pair m)) : scale w ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,NeZero.ne m⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum (g:=fun _ : ℕ => (budget m)^2 + ((N:ℝ)+K)*budget m) ?_).trans_eq
    (by rw [sum_const,nsmul_eq_mul])
  intro s hs
  refine le_trans ?_ (block_weighted (Nat.dvd_of_mem_divisors hs) N K)
  rw [mul_sum]
  refine (sum_congr rfl (g:=fun w : Pair m => Real.sqrt s * cost N K w) ?_).le.trans ?_
  · intro w hw
    rw [(mem_filter.mp hw).2]
  · exact sum_le_sum_of_subset_of_nonneg (block_contains s) (by intros; unfold cost; positivity)

theorem box_error (ho : Odd m) (hs : Squarefree m) (A b : ℤ)
    (hA : IsUnit (A:ZMod m)) (hb : IsUnit (b:ZMod m))
    (x : Pair m) {r : ZMod m} (hr : IsUnit r) (N K : ℕ) :
    ‖(m:ℂ)^2 * count A b x r N K - zeros A b m * (N*K:ℂ)‖ ≤
    scaledErr m ((N:ℝ)+K) := by
  obtain ⟨u,rfl⟩ := hr
  rw [zeros,remainder A b x (u⁻¹).isUnit (Units.inv_mul u)]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun w _ =>
    term_le ho hs A b hA hb x (u⁻¹).isUnit N K w).trans ?_)
  rw [← mul_sum]
  have hu : 0 ≤ mult m * Real.sqrt m := by unfold mult; positivity
  exact (mul_le_mul_of_nonneg_left (fibre_bound (m:=m) N K) hu).trans_eq
    (by unfold scaledErr; ring)

#print axioms zeros_le
#print axioms fibre_bound
#print axioms box_error
end
end FourSelmer.Conic

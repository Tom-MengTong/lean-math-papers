import ConicManuscript
import NormRotation
import ResidueProjection

/-! Turn the uniform complex conic estimate into an ℓ¹ bound for the
whole table of integer counts, with no loss in the number of addresses. -/
open Finset FourSelmer.Replace FourSelmer.Conic
namespace FourSelmer.NormGrid
noncomputable section

lemma table_error {ι : Type} [Fintype ι] (f : ι → ℝ) (z : ℂ) (D : ℝ)
    (H : ∀ F : ι → ℂ, (∀ x, ‖F x‖ ≤ 1) →
      ‖(∑ x, (f x : ℂ) * F x) - (∑ x, F x) * z‖ ≤ D) :
    ∑ x, |f x - z.re| ≤ D := by
  let F (x : ι) : ℂ := if z.re ≤ f x then 1 else -1
  have h (x : ι) : ‖F x‖ ≤ 1 := by unfold F; split <;> simp
  refine le_trans ?_ (H F h)
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [sum_mul,←sum_sub_distrib,Complex.re_sum]
  refine le_of_eq (sum_congr rfl fun x _ => ?_)
  unfold F
  split
  · next he => simp [abs_of_nonneg (sub_nonneg.mpr he)]
  · next he => rw [abs_of_neg (sub_neg.mpr (not_le.mp he))]; simp [sub_eq_add_neg,add_comm]

structure Box where
  A : ℤ
  b : ℤ
  m : ℕ
  nz : NeZero m
  a : ℤ
  c : ℤ
  H : ℕ
  J : ℕ

attribute [instance] Box.nz
namespace Box
variable (D : Box)
def coord (x : ℕ × ℕ) : ℤ × ℤ := (D.a+x.1,D.c+x.2)
def T := ((range D.H) ×ˢ (range D.J)).filter fun x =>
  N D.A (plane D.m (D.coord x)) = (D.b:ZMod D.m)
def π (R : ℕ) (x : ℕ × ℕ) := plane R (D.coord x)
def area := (D.H : ℝ)*D.J/D.m

lemma proj (R i j : ℕ) : D.π R (i,j) = point R D.a D.c i j := by
  simp [π,plane,coord,point]

theorem count {R : ℕ} [NeZero R] (F : Plane R → ℂ) :
    ∑ x ∈ D.T, F (D.π R x) = rectangle D.m D.A D.b D.a D.c D.H D.J F := by
  rw [T,sum_filter,sum_product,rectangle]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change (if N D.A (D.π D.m (i,j)) = _ then _ else _) = _
  rw [proj,proj,psi,N]
  split <;> simp

variable {D} {m R : ℕ} [NeZero R]
def model (D : Box) (R : ℕ) [NeZero R] :=
  centre D.A D.b D.m ((D.H:ℝ)/R) ((D.J:ℝ)/R) / (D.m:ℂ)^2

lemma fibers (ho : Odd D.m) (hs : Squarefree D.m) (hA : IsUnit (D.A:ZMod D.m))
    (hb : IsUnit (D.b:ZMod D.m)) (hr : R.Coprime D.m) :
    ∑ u, |fiberMass D.T (fun _ => 1) (D.π R) u - (D.model R).re| ≤
      discrepancy D.m R D.H D.J := by
  refine table_error _ _ _ fun F hF => ?_
  rw [← fiber_sum]
  simp only [Complex.ofReal_one,one_mul,count]
  have hn : (0 : ℝ) < D.m := by exact_mod_cast NeZero.pos D.m
  have hn' : (D.m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D.m
  have H := aggregate ho hs D.A D.b D.a D.c hA hb hr D.H D.J F hF
  unfold discrepancy
  rw [le_div_iff₀ (by positivity), mul_comm, ← Complex.norm_natCast, ←norm_pow,
    ←norm_mul,mul_sub,mul_left_comm ((D.m:ℂ)^2),model, mul_div_cancel₀ _ (pow_ne_zero 2 hn')]
  exact H

#print axioms count
#print axioms fibers
end Box
end
end FourSelmer.NormGrid

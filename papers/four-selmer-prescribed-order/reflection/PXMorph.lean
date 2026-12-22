import PXRational
import PXAxes
import PXPoints

/-! Choose the least root on the completed-square model, and
retain its label on all twists, including the negative twists. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical TauCeti
open FourSelmer.Twist
namespace FourSelmer.Signed
open Patch

variable {W : WeierstrassCurve ℚ} {e a b : ℚ}

theorem scaled (r : Roots (FourSelmer.Twist.model W (1:ℚ)) e a b) {t : ℚ} (n : t ≠ 0) :
    Roots (FourSelmer.Twist.model W t) (t*e) (t*a) (t*b) := by
  have i := r.A2
  have j := r.A4
  have k := r.A6
  simp only [FourSelmer.Twist.model,one_pow,one_mul] at i j k
  refine ⟨rfl,?_,rfl,?_,?_,mul_ne_zero n r.left,mul_ne_zero n r.right,
    (mul_right_inj' n).ne.mpr r.diff⟩
  · simp only [FourSelmer.Twist.model,i]
    ring
  · simp only [FourSelmer.Twist.model,j]
    ring
  simp only [FourSelmer.Twist.model,k]
  ring

theorem Roots.scaled_by (r : Roots (FourSelmer.Twist.model W (1:ℚ)) e a b) (d : ℤ) (g : Squarefree d) :
    Roots (family W d) ((d:ℚ)*e) ((d:ℚ)*a) ((d:ℚ)*b) := by
  rw [family,part_id g]
  exact scaled r (Int.cast_ne_zero.mpr g.ne_zero)

variable {K : Type} [Field K] [CharZero K]
local notation "φ" => algebraMap ℚ K

lemma ratio {m n : ℤ} (i : m ≠ 0) (j : n ≠ 0)
    (sq : IsSquare ((n:K)/(m:K))) : ∃ u : K, u ≠ 0 ∧
    φ ((n:ℚ)*a) = φ ((m:ℚ)*a)*u^2 ∧ φ ((n:ℚ)*b) = φ ((m:ℚ)*b)*u^2 := by
  obtain ⟨u,hu⟩ := sq
  have f : (n:K) = (m:K)*u^2 := by
    rw [pow_two,mul_comm (m:K)]
    exact (div_eq_iff (Int.cast_ne_zero.mpr i)).mp hu
  have nu : u ≠ 0 := by
    intro l
    exact (Int.cast_ne_zero.mpr j : (n:K) ≠ 0) (by rw [f,l]; ring)
  refine ⟨u,nu,?_,?_⟩ <;> rw [map_mul,map_mul,map_intCast,map_intCast,f] <;> ring

#print axioms Roots.scaled_by
#print axioms ratio
end FourSelmer.Signed

import NormElem
import PadUnit

/-! Explicit exceptional primes suffice even for rational norm points
with nonintegral coordinates. -/
namespace FourSelmer.Place
noncomputable section
variable {A p : ℕ} [Fact p.Prime]

lemma large_unit {n : ℕ} (hn : n ≠ 0) (h : n < p) :
    ‖(n:ℚ_[p])‖ = 1 := outside_unit (fun e => h.not_ge (Nat.le_of_dvd (by omega) e))

lemma rat_bound {r : ℚ} (h : r.den < p) : ‖(r:ℚ_[p])‖ ≤ 1 := by
  rw [Rat.cast_def,norm_div,large_unit r.den_nz h,div_one]
  exact Padic.norm_int_le_one _

lemma rat_unit {r : ℚ} (hr : r ≠ 0) (h : r.den < p) (h' : r.num.natAbs < p) :
    ‖(r:ℚ_[p])‖ = 1 := by
  rw [Rat.cast_def,norm_div,large_unit r.den_nz h,div_one]
  have hn : r.num.natAbs ≠ 0 := by simp [hr]
  simpa only [norm_natAbs] using
    (large_unit hn h' : ‖(r.num.natAbs:ℚ_[p])‖ = 1)

namespace Point

def bound (a : Point A) := a.x.den + a.y.den + a.N.den + a.N.num.natAbs
lemma val_le (a : Point A) (ha : a.bound < p) {r : ℚ_[p]} (hr : ‖r‖ ≤ 1) :
    ‖a.val r‖ ≤ 1 := by
  unfold bound at ha
  refine (Padic.nonarchimedean _ _).trans (max_le (rat_bound (by omega)) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (rat_bound (by omega))).trans hr

lemma val_unit (a : Point A) (ha : a.bound < p) {r : ℚ_[p]} (hr : ‖r‖ ≤ 1)
    (hs : r^2 = A) : ‖a.val r‖ = 1 := by
  have hu : ‖(a.N:ℚ_[p])‖ = 1 := rat_unit a.N_ne
    (by unfold bound at ha; omega) (by unfold bound at ha; omega)
  rw [← val_norm a hs,norm_mul] at hu
  exact (val_le a ha hr).antisymm
    (hu.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (val_le a ha (by rwa [norm_neg]))))

#print axioms val_unit
end Point
end
end FourSelmer.Place

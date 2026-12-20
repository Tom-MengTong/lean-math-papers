module

public import CasselsArithmetic.MixedAbscissa

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

def Z (r : Row) (g : Closure) := (r.A:Closure)+g*r.B
def H (r : Row) (D : ℕ) (g : Closure) := 4*g*D*(r.N:Closure)

omit [(Xcurve r D).IsElliptic] in
theorem norm (r : Row) (hg : g^2 = 5) :
    Z r g * Z r (-g) = (r.N:Closure) := by
  simp only [Z,Row.N]
  push_cast
  linear_combination -(r.B:Closure)^2*hg

theorem rad_prod (D : ℕ) (hg : g^2 = 5) :
    radU D g * radU D (-g) = 4*g*D ∨ radU D g * radU D (-g) = -(4*g*D) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [mul_pow,radU_sq,radU_sq]
  linear_combination (-20*(D:Closure)^2)*hg

def oriented (h : Good r D) (hg : g^2 = 5) : (Xcurve r D).TorsionCoeff 4 :=
  if radU D g * radU D (-g) = 4*g*D then halfT h hg else
    (rad_data h hg).lift4 - (rad_data h (opposite_label hg)).lift4

theorem aligned :
    matchFour h k hg (oriented h hg) = oriented k hg := by
  unfold oriented
  split
  · exact match_halfT _ _ _
  rw [map_sub,matchFirst,matchSecond]

theorem doubled :
    oriented h hg + oriented h hg = marked4 (-2*coeffA r D) (coeffT r D) := by
  unfold oriented
  split
  · exact double_halfT _ _
  rw [← sum_marked h hg]
  have d := killed_four (rad_data h (opposite_label hg)).lift4
  change ((2:ℕ) * 2) • (rad_data h (opposite_label hg)).lift4 = 0 at d
  rw [mul_smul,two_smul,two_smul] at d
  rw [sub_add_sub_comm,sub_eq_add_neg,neg_eq_of_add_eq_zero_left d]

set_option maxHeartbeats 600000 in
theorem position :
    ∃ (y : Closure) (p : ((Xcurve r D)⁄Closure).toAffine.Nonsingular (H r D g) y),
      (oriented h hg).val = (Xcurve r D).pointCoeffEquiv (.some _ _ p) := by
  have eq : first r D g ^ 2 - second r D g ^ 2 = first r D (-g) ^ 2 := by
    rw [delta_sq _ _ hg,first_sq _ _ (opposite_label hg)]
  have f : first r D g * first r D (-g) =
      (radU D g * radU D (-g))*(r.N:Closure) := by
    rw [← norm r hg]
    unfold first Z
    ring
  unfold oriented
  split
  next a =>
    obtain ⟨y,p,e⟩ := abscissa (rad_data h hg) (rad_data h (opposite_label hg)) eq
    have v : H r D g = first r D g * first r D (-g) := by rw [f,a];rfl
    rw [v]
    exact ⟨y,p,by simp only [halfT,HalfData.lift4,AddSubgroup.coe_add,← map_add,e]⟩
  next a =>
    obtain ⟨y,p,e⟩ := abscissa (rad_data h hg) (rad_data h (opposite_label hg)).both
      (by rw [neg_sq]; exact eq)
    have v : H r D g = first r D g * -first r D (-g) := by
      rw [mul_neg,f,(rad_prod D hg).resolve_left a,neg_mul,neg_neg]; rfl
    rw [v,sub_eq_add_neg,← HalfData.lift4_neg]
    exact ⟨y,p,by simp only [HalfData.lift4,AddSubgroup.coe_add,← map_add,e]⟩

end Mixed
end
end CasselsRelations.Arith

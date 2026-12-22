import TTKummer
import TTPrimes
import TTVals

/-! Two valuation bits detect rational two-torsion. No Selmer
decomposition is used. -/
open WeierstrassCurve.Affine FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d r : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]

lemma detects_point {u P M : ℚ} [(Family.curve u P M).IsElliptic]
    [Fact p.Prime] [Fact r.Prime]
    (hu : u ≠ 0) (hP : P ≠ 0) (hM : M ≠ 0) (hS : P+M ≠ 0)
    (g : padicValRat p (-(2*u*P)) = 1) (h : padicValRat p (2*u*M) = 0)
    (j : padicValRat r (2*u*M) = 1)
    (v : (Family.curve u P M).toAffine.Point) (hv : (2:ℕ) • v = 0)
    (a : vbit p (K₂ (Family.curve u P M) τ σ v) = 0)
    (b : vbit r (K₂ (Family.curve u P M) τ σ v) = 0) : v = 0 := by
  cases v with
  | zero => rfl
  | @some x y H =>
    have nz : 2*u*P ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu) hP
    have nr : 2*u*M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hu) hM
    rw [(kummer_visible τ σ hu hP hM hS H).vbit_eq] at a b
    obtain ⟨rfl,hx⟩ := Family.yzero H hv
    rcases hx with rfl|rfl|rfl
    · rw [Family.entry,ite_eq_left (rfl : (0:ℚ) = 0),zero_add,zero_sub,mul_neg,← neg_mul,
        padicValRat.mul (neg_ne_zero.mpr nz) nr,g,h] at a
      exact False.elim ((by decide : (((1:ℤ)+0:ℤ):F) ≠ 0) a)
    · rw [Family.entry,ite_eq_right (neg_ne_zero.mpr nz),g] at a
      exact False.elim ((by decide : ((1:ℤ):F) ≠ 0) a)
    · rw [Family.entry,ite_eq_right nr,j] at b
      exact False.elim ((by decide : ((1:ℤ):F) ≠ 0) b)

theorem Pivotal.detect (s : RowSize l k p d) (t : Pivotal ν l k p d r)
    {x : Two (model ν l k p d) τ σ} (hx : x ∈ torsionPart _ τ σ)
    (a : vbit p x = 0) (b : vbit r x = 0) : x = 0 := by
  let _ : Fact p.Prime := ⟨s.prime⟩
  let _ : Fact r.Prime := ⟨t.prime⟩
  obtain ⟨u,w,y⟩ := s.shifts ν
  rw [← SetLike.mem_coe,torsionPart_set] at hx
  obtain ⟨v,hv,rfl⟩ := hx
  rw [detects_point u w y (s.sum ν) t.left t.right t.lower v hv a b,map_zero]

#print axioms detects_point
#print axioms Pivotal.detect
end FourSelmer.Pick

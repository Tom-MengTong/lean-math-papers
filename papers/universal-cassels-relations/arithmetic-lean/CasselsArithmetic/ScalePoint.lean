module

public import CasselsArithmetic.SignedTransfer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D B : ℕ} {K : Type} [Field K] [CharZero K]

theorem ab {m : ℕ} (r : Row) (e : B = D*m) :
    (coeffA r B:K) = m*(coeffA r D:K) ∧ (coeffB r B:K) = (m:K)^2*(coeffB r D:K) := by
  rw [e]; unfold coeffA coeffB; push_cast; constructor <;> ring

theorem root_scale {m : ℕ} (e : B = D*m) (r : Row) (u : K) :
    sourceX r B u = (m:K)*sourceX r D u := by
  unfold sourceX
  rw [(ab r e).1,e];push_cast;ring

open HalfData in
theorem scaled_point [(E r D).IsElliptic] [(E r B).IsElliptic]
    {m : ℕ} (e : B = D*m) {t : K} (s : (m:K) = t*t) {x y : K}
    (H : ((E r D)⁄K).toAffine.Nonsingular x y) :
    ((E r B)⁄K).toAffine.Nonsingular (m*x) (t^3*y) := by
  have l := H.1
  apply equation_iff_nonsingular.mp
  rw [equation_iff,c1,c2,c3,c4,c6] at l ⊢
  rw [(ab r e).1,(ab r e).2,s]
  linear_combination t^6*l

/-- The third argument is a nonzero root. At that root one must use
the derivative, so the scaling factor is squared. -/
def desc (r : Row) (D : ℕ) (z x : K) : K :=
  if x = z then 3*z^2 + 2*(coeffA r D:K)*z + (coeffB r D:K) else x-z

theorem desc_scale {m : ℕ} (e : B = D*m) (pos : 0 < m) (s : IsSquare (m:K))
    (r : Row) (z x : K) :
    IsSquare (desc r B ((m:K)*z) ((m:K)*x) * desc r D z x) := by
  classical
  have nm : (m:K) ≠ 0 := by exact_mod_cast pos.ne'
  unfold desc
  rw [mul_right_inj' nm]
  split
  · rw [(ab r e).1,(ab r e).2]
    refine ⟨m*(3*z^2+2*(coeffA r D:K)*z+(coeffB r D:K)),?_⟩
    ring
  · rw [← mul_sub,mul_assoc]
    exact s.mul ⟨_,rfl⟩

end Signed
end
end CasselsRelations.Arith

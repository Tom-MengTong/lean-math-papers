import CVRep

/-! No separate positivity assumptions on indices of the matrix entries.
At any root, evaluation sends an étale unit to a unit of the field. -/
noncomputable section
open Polynomial
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer

lemma Family.Writes.first {K : Type*} [Field K] {W : WeierstrassCurve.Affine K}
    {z : W.M} {U V a b c : K} (h : Family.Writes W U V a b c z)
    (he : W.f.eval 0 = 0) : a ≠ 0 := by
  obtain ⟨p,u,hu,_,e⟩ := h
  let f := AdjoinRoot.lift (f:=W.f) (RingHom.id K) 0 (by rwa [eval₂_id])
  have hn : f (u:W.A) ≠ 0 := (u.isUnit.map f).ne_zero
  rw [hu] at hn
  simp only [Prod.mk.injEq] at e
  simpa only [f,AdjoinRoot.lift_mk,eval₂_id,e.1] using hn

namespace Pick
variable {τ : QFinPlaces} {σ : QRealPlace} {d P M b c : ℚ}
  [h : (Family.curve d P M).IsElliptic] {A : ℕ}

lemma Represents.index {x : Two (Family.curve d P M) τ σ}
    (e : Represents x (2*d*P) (2*d*M) A b c) : A ≠ 0 :=
  Nat.cast_ne_zero.mp (Family.Writes.first e (Family.roots d P M).1)

theorem Represents.local_all {a : ℚ} {x : Two (Family.curve d P M) τ σ}
    (e : Represents x (2*d*P) (2*d*M) a b c) (p : ℕ) [Fact p.Prime]
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    Nonempty (Place.Cover.Sol (↑(2*d*P):ℚ_[p]) ↑(2*d*M) a b c) :=
  Represents.local_point p hd hp hm hs rfl e

#print axioms Represents.index
#print axioms Represents.local_all
end Pick
end FourSelmer

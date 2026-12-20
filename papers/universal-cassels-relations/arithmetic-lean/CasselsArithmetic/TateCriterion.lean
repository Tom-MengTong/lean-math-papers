module

public import CasselsArithmetic.ImageTest
public import CasselsArithmetic.TateSum
public import CasselsArithmetic.SharedDefect

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
open QuotientAddGroup
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)

/-- Forget both the raw-lift and the finite-support predicates. -/
def forgetLeft (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) :
    tateLeft ψ τ d →+ ψ.dual.selmerGroup (L := Loc) τ :=
  (liftDomain ψ τ).subtype.comp (tateLeft ψ τ d).subtype

/-- Completeness of the left-hand tests only. Nothing here asserts
that every Selmer class satisfies the reciprocity condition on the right. -/
def LeftExact (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2) : Prop :=
  Function.Surjective (forgetLeft ψ τ d) ∧ ∀ x,
    tateSum ψ τ d x = 0 ↔ x.val.val ∈ (ψ.selmerGroupTorsionToDual (L := Loc) τ).range

set_option maxHeartbeats 460000 in
theorem tate_image_test [Finite (ShaDefect ψ τ d)] :
    Finite (tateSum ψ τ d).range ∧
      Nat.card (tateSum ψ τ d).range ≤ Nat.card (ShaDefect ψ τ d) ∧
      (Nat.card (tateSum ψ τ d).range = Nat.card (ShaDefect ψ τ d) ↔ LeftExact ψ τ d) := by
  have k : ∀ y, obstruction ψ τ d y = 0 → ∃ x, forgetLeft ψ τ d x = y := by
    intro y e
    exact (lifted_zero ψ τ d y ((obstruction_exact ψ τ d y).mp e)).imp fun _ h => h.1
  have z : ∀ x, obstruction ψ τ d (forgetLeft ψ τ d x) = 0 → tateSum ψ τ d x = 0 :=
    fun x h => projected_zero ψ τ d x ((obstruction_exact ψ τ d _).mp h)
  have main := @image_test
    ↥(tateLeft ψ τ d) ↥(ψ.dual.selmerGroup (L := Loc) τ) (ShaDefect ψ τ d)
    (tateRight ψ τ d →+ ZMod 2)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (forgetLeft ψ τ d) (obstruction ψ τ d)
    (tateSum ψ τ d) (obstruction_onto ψ τ d) k z
  refine ⟨main.1,main.2.1,main.2.2.trans (and_congr_right fun _ => forall_congr' fun x => ?_)⟩
  exact iff_congr Iff.rfl (obstruction_exact ψ τ d (forgetLeft ψ τ d x))

theorem card_budget {b q t n : ℕ} (h : b * q = 2^(2*n)) (u : t ≤ q) :
    b * t ≤ 2^(2*n) ∧ (b * t = 2^(2*n) ↔ t = q) := by
  have p : 0 < b := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at h
    exact (by positivity : 0 < (2:ℕ)^(2*n)).ne h
  rw [← h]
  exact ⟨Nat.mul_le_mul_left _ u,⟨Nat.eq_of_mul_eq_mul_left p,fun e => by rw [e]⟩⟩

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

set_option maxHeartbeats 550000 in
/-- A scalar test for the missing left exactness on the aligned family.
Finiteness of the relevant Sha quotient follows from the coordinate presentation. -/
theorem Good.tate_bound (h : Good r D) (c : Certified r o.d)
    (a : Aligned o L f D) (v : covered o r) (τ : Places) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    let b := Nat.card (Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl)
    ∃ ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine,
    ∃ d : ψ.degree = 2, Finite (tateSum ψ τ d).range ∧
      b * Nat.card (tateSum ψ τ d).range ≤ 2^(2*n) ∧
      (b * Nat.card (tateSum ψ τ d).range = 2^(2*n) ↔ LeftExact ψ τ d) := by
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  exact (h.defect_presentation c a v τ).imp fun ψ rψ => rψ.imp fun d rd =>
    rd.elim fun p hp => by
      let _ : Finite (ShaDefect ψ τ d) := Finite.of_surjective p hp.2.1
      have main := tate_image_test ψ τ d
      have bnd := card_budget hp.1 main.2.1
      exact ⟨main.1,bnd.1,bnd.2.trans main.2.2⟩

end
end CasselsRelations.Arith

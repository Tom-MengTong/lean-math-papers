module

public import CasselsArithmetic.SignedTransfer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {r : Row} {D : ℕ} [(E r D).IsElliptic] {g : Closure} (h : Good r D) (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K]

theorem fixes (σ : AbsoluteGaloisGroup ℚ) :
    σ • root h hg = root h hg ↔ σ g = g := by
  rw [move]
  have sq := (mapped_label hg σ).trans hg.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
  · exact iff_of_true (by congr 1) e
  have a : σ g ≠ g := by
    intro b
    have z : g = 0 := by linear_combination (e - b) / 2
    rw [z] at hg
    norm_num at hg
  refine iff_of_false (fun b => separate h hg (b.symm.trans ?_)) a
  congr 1
include h hg in
theorem ordinary_res_inj (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (ι : SeparableClosure K →ₐ[K] SeparableClosure (SplitField (τ g))) :
    Function.Injective (((E r D)⁄K).torsionRes ι 2) := by
  let P := root h hg
  let T := ((E r D)⁄K).twoTorsionCoeff marked_smooth marked_y
  let A := atTwo τ (E r D)
  have n : P ≠ 0 := nonzero h hg
  refine split_inj (τ g) (by rw [← map_pow,hg,map_ofNat]) (A P) T
    (fun q => n (A.injective (q.trans (map_zero _).symm)))
    (twoTorsionCoeff_ne_zero _ _ _) ?_ ?_ ?_ ι
  · intro f
    exact not_T h hg (A.injective (f.trans (mark_bc (r := r) (D := D) τ).symm))
  · intro σ
    have t : σ • A P = A (absoluteGaloisGroupMap τ σ • P) :=
      ((E r D).torsionCoeffBaseChange_smul τ 2 σ P).symm
    rw [t,A.injective.eq_iff,fixes,← τ.injective.eq_iff]
    erw [absoluteGaloisGroupMap_commutes τ σ g]
    rfl
  · intro σ
    apply Subtype.ext
    rw [coe_smul_torsionCoeff,coe_twoTorsionCoeff,smul_basePointCoeff]


end Signed
end
end CasselsRelations.Arith

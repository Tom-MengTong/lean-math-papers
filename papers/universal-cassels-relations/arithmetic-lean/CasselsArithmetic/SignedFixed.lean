module

public import CasselsArithmetic.SignedInert

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


open HalfData
variable {r : Row} {D : ℕ} [(E r D).IsElliptic] {K : Type} [Field K] [CharZero K]
    [DecidableEq K]
local notation "Y" => (E r D)⁄K

theorem rational_two (h : Good r D) (ns : ¬IsSquare (5:K)) (P : (Y).toAffine.Point)
    (e : P+P = 0) : P = 0 ∨ P = localT (coeffA r D) (coeffB r D) K := by
  rcases P with _|⟨x,y,H⟩
  · exact Or.inl rfl
  have y0 : y = 0 := by
    by_contra t
    have ne : y ≠ (Y).toAffine.negY x y := by
      unfold negY
      rw [c1,c3]
      intro eq
      apply t
      linear_combination eq / 2
    rw [Point.add_self_of_Y_ne ne] at e
    exact Point.some_ne_zero _ e
  subst y
  right
  suffices x = 0 by subst x;rfl
  have eq := H.1
  rw [equation_iff,c1,c2,c3,c4,c6] at eq
  by_contra t
  have fx := (mul_eq_zero.mp (show x*(x^2+(coeffA r D:K)*x+(coeffB r D:K)) = 0 by
    linear_combination -eq)).resolve_left t
  have q : (coeffA r D:K)^2 - 4*(coeffB r D:K) = 5*(4*(r.N.natAbs:K)*D)^2 := by
    have d : (coeffA r D:K)^2 - 4*(coeffB r D:K) = (coeffT r D:K) := by
      exact_mod_cast norm_relation r D
    rw [d];unfold coeffT;push_cast;ring
  have n := h.n
  have d := h.d
  apply ns
  apply (cancel_square _ (show 4*(r.N.natAbs:K)*D ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast n))
      (by exact_mod_cast d.ne'))).mp
  exact ⟨2*x+(coeffA r D:K),by linear_combination -q - 4*fx⟩

theorem fixed_size (h : Good r D) (ns : ¬IsSquare (5:K)) :
    Nat.card (H0 (AbsoluteGaloisGroup K) ((Y).TorsionCoeff 2)) = 2 := by
  let T := (Y).twoTorsionCoeff marked_smooth marked_y
  have mt : T ∈ H0 (AbsoluteGaloisGroup K) ((Y).TorsionCoeff 2) := by
    apply (FixedPoints.mem_addSubgroup _ _ _).mpr
    intro σ
    apply Subtype.ext
    unfold T
    rw [coe_smul_torsionCoeff,coe_twoTorsionCoeff,smul_basePointCoeff]
  apply (Nat.card_eq_two_iff' 0).mpr
  refine ⟨⟨T,mt⟩,fun e => twoTorsionCoeff_ne_zero _ _ _ (congrArg Subtype.val e),?_⟩
  intro z nz
  have m : z.val.val ∈ H0 (AbsoluteGaloisGroup K) (Y).PointCoeff :=
    (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ =>
      congrArg Subtype.val ((FixedPoints.mem_addSubgroup _ _ _).mp z.property σ)
  obtain ⟨P,w⟩ := (Y).basePointEquivInvariants.surjective ⟨_,m⟩
  have p : (Y).basePointCoeff P = z.val.val := ((Y).coe_basePointEquivInvariants P).symm.trans (congrArg Subtype.val w)
  have u : P + P = 0 := by
    apply (Y).basePointCoeff_injective
    rw [map_add,p,map_zero,← two_smul ℕ]
    exact AddSubgroup.torsionBy.nsmul_iff.mp z.val.property
  rcases rational_two h ns P u with rfl|rfl
  · exact (nz (Subtype.ext (Subtype.ext (p.symm.trans (map_zero _))))).elim
  exact Subtype.ext (Subtype.ext (p.symm.trans (coe_twoTorsionCoeff _ _ _).symm))

end Signed
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.TestTransport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {r s : Row} {D : ℕ} {g : Closure}
variable [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
variable (h : Good r D) (k : Good s D) (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

variable {u : K} (e : u^2 = 5)

abbrev readP (r : Row) (D : ℕ) [(Xcurve r D).IsElliptic] (e : u^2 = 5) :=
  tests (((Xcurve r D)⁄K).twoTorsionCharacter (root_smooth (target_root r D u e))
    (label_y _) (two_unit K))

omit [(Xcurve s D).IsElliptic] in
theorem root_bc {j : Closure} (hj : j^2 = 5)
    (eq : τ j = algebraMap K (SeparableClosure K) u) :
    ∃ t : (Xcurve r D).TorsionCoeff 2,
      intoFour _ t = (rad_data h hj).lift4 + (rad_data h hj).lift4 ∧
      (Xcurve r D).torsionCoeffBaseChange τ 2 t =
        ((Xcurve r D)⁄K).twoTorsionCoeff (root_smooth (target_root r D u e)) (label_y _) := by
  let P := pointAt (target_root r D j hj)
  let t : (Xcurve r D).TorsionCoeff 2 :=
    ⟨(Xcurve r D).pointCoeffEquiv P,by
      rw [AddSubgroup.torsionBy.nsmul_iff,← map_nsmul,two_smul,pointAt_twice,map_zero]⟩
  refine ⟨t,?_,?_⟩
  · apply Subtype.ext
    rw [AddSubgroup.coe_add]
    change (Xcurve r D).pointCoeffEquiv P = (Xcurve r D).pointCoeffEquiv (rad_data h hj).liftPoint +
      (Xcurve r D).pointCoeffEquiv (rad_data h hj).liftPoint
    rw [← map_add,(rad_data h hj).twice_lift]
    apply congrArg (Xcurve r D).pointCoeffEquiv
    unfold P pointAt
    erw [Point.some.injEq]
    exact ⟨(first_sq r D hj).symm,rfl⟩
  apply Subtype.ext
  rw [(Xcurve r D).coe_torsionCoeffBaseChange τ,coe_twoTorsionCoeff,basePointCoeff_some]
  change (Xcurve r D).pointCoeffBaseChange τ ((Xcurve r D).pointCoeffEquiv (pointAt _)) = _
  unfold pointAt
  erw [(Xcurve r D).pointCoeffBaseChange_pointCoeffEquiv_some τ]
  apply congrArg ((Xcurve r D)⁄K).pointCoeffEquiv
  erw [Point.some.injEq,map_zero,map_zero]
  refine ⟨?_,rfl⟩
  change τ (targetX r D j) = algebraMap K (SeparableClosure K) (targetX r D u)
  simp only [targetX,map_add,map_mul,map_ratCast,map_intCast,map_natCast,map_pow,map_ofNat,eq]

theorem carry_second (z : H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)) :
    readP s D e (carry h k hg τ z) = readP r D e z := by
  refine carry_test _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective ?_ _
  obtain ⟨j,hj,w⟩ : ∃ j : Closure, j^2 = 5 ∧ τ j = algebraMap K (SeparableClosure K) u := by
    have t : (τ g)^2 = (algebraMap K (SeparableClosure K) u)^2 := by
      rw [← map_pow,← map_pow,hg,e,map_ofNat,map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with t|t
    · exact ⟨g,hg,t⟩
    exact ⟨-g,opposite_label hg,by rw [map_neg,t,neg_neg]⟩
  obtain ⟨x,ex,bx⟩ := root_bc h τ e hj w
  obtain ⟨y,ey,by'⟩ := root_bc k τ e hj w
  rw [← bx,← by',atMap_base]
  apply congrArg ((Xcurve s D).torsionCoeffBaseChange τ 2)
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) x) = _
  rw [restriction,ex,ey,map_add,matchBoth h k hg hj]

omit [(Xcurve s D).IsElliptic] in
include h in
theorem read_ext (x y : H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2))
    (a : readT (-2*coeffA r D) (coeffT r D) K x = readT (-2*coeffA r D) (coeffT r D) K y)
    (b : readP r D e x = readP r D e y) : x = y :=
  separate_tests _ _ _ _ (h.roots_ne e).2.symm x y a b
end
end CasselsRelations.Arith

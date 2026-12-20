module

public import CasselsArithmetic.MarkTransport
public import CasselsArithmetic.TwoTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

section
variable {K : Type} [Field K] [CharZero K] [DecidableEq K] {W : WeierstrassCurve K} [W.IsElliptic]

variable {V : WeierstrassCurve K} [V.IsElliptic] {x y u v : K}
    (p : W.toAffine.Nonsingular x y) (e : W.toAffine.polynomialY.evalEval x y = 0)
    (q : V.toAffine.Nonsingular u v) (d : V.toAffine.polynomialY.evalEval u v = 0)

theorem test_kernel (z : W.TorsionCoeff 2) :
    W.twoTorsionCharacter p e (two_unit K) z = 0 ↔ z = 0 ∨ z = W.twoTorsionCoeff p e := by
  rw [twoTorsionCharacter_eq_zero_iff,← coe_twoTorsionCoeff _ p e]
  exact or_congr ⟨fun h => Subtype.ext h,fun h => by rw [h];rfl⟩ Subtype.val_inj

theorem carry_test (f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] V.TorsionCoeff 2)
    (i : Function.Injective f) (m : f (W.twoTorsionCoeff p e) = V.twoTorsionCoeff q d)
    (z : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) :
    tests (V.twoTorsionCharacter q d (two_unit K))
      (explicitCoeff1 _ _ f continuous_of_discreteTopology z) =
    tests (W.twoTorsionCharacter p e (two_unit K)) z := by
  have eq : (V.twoTorsionCharacter q d (two_unit K)).comp f =
      W.twoTorsionCharacter p e (two_unit K) := by
    ext1 t
    apply two_ext (natCard_kummerCoeff (two_unit K))
    change V.twoTorsionCharacter _ _ _ (f t) = 0 ↔ _
    rw [test_kernel,test_kernel,← m,← map_zero f,i.eq_iff,i.eq_iff]
  rw [tests,tests,← AddMonoidHom.comp_apply,← explicitCoeff1_comp]
  exact congrArg (fun f : W.TorsionCoeff 2 →+[AbsoluteGaloisGroup K] KummerCoeff K 2 => tests (W := W) f z) eq
end

variable {r s : Row} {D : ℕ} {g : Closure}
variable [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
variable (h : Good r D) (k : Good s D) (hg : g^2 = 5)
variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
  (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)

omit [DecidableEq K] in
theorem label_y {a b : ℚ} (x : K) :
    ((model a b)⁄K).toAffine.polynomialY.evalEval x 0 = 0 := by
  rw [evalEval_polynomialY]
  simp [model]

omit [(Xcurve s D).IsElliptic] in
theorem mark_bc :
    ∃ t : (Xcurve r D).TorsionCoeff 2, intoFour _ t = marked4 (-2*coeffA r D) (coeffT r D) ∧
      (Xcurve r D).torsionCoeffBaseChange τ 2 t =
       ((Xcurve r D)⁄K).twoTorsionCoeff marked_smooth marked_y := by
  let h0 : (Xcurve r D).toAffine.Nonsingular 0 0 := by
    apply equation_iff_nonsingular.mp
    rw [equation_iff];simp [Xcurve,model]
  have hy : (Xcurve r D).toAffine.polynomialY.evalEval 0 0 = 0 := by
    rw [evalEval_polynomialY_zero];rfl
  refine ⟨(Xcurve r D).twoTorsionCoeff h0 hy,?_,?_⟩
  · apply Subtype.ext
    change ((Xcurve r D).twoTorsionCoeff h0 hy).val = _
    rw [coe_twoTorsionCoeff,basePointCoeff_some]
    apply congrArg (Xcurve r D).pointCoeffEquiv
    erw [Point.some.injEq,map_zero]
    exact ⟨rfl,rfl⟩
  apply Subtype.ext
  rw [(Xcurve r D).coe_torsionCoeffBaseChange τ,coe_twoTorsionCoeff,coe_twoTorsionCoeff,
    basePointCoeff_some,basePointCoeff_some]
  erw [(Xcurve r D).pointCoeffBaseChange_pointCoeffEquiv_some τ]
  apply congrArg ((Xcurve r D)⁄K).pointCoeffEquiv
  erw [Point.some.injEq,map_zero,map_zero,map_zero]
  exact ⟨rfl,rfl⟩

abbrev readT (a b : ℚ) [(model a b).IsElliptic] (K : Type) [Field K] [CharZero K] [DecidableEq K] :=
  tests (((model a b)⁄K).twoTorsionCharacter marked_smooth marked_y (two_unit K))

theorem carry_first (z : H1 (AbsoluteGaloisGroup K) (((Xcurve r D)⁄K).TorsionCoeff 2)) :
    readT (-2*coeffA s D) (coeffT s D) K (carry h k hg τ z) =
    readT (-2*coeffA r D) (coeffT r D) K z := by
  refine carry_test _ _ _ _ _ (atMap_bij τ _ (matchTwo_bijective h k hg)).injective ?_ _
  obtain ⟨x,ex,bx⟩ := mark_bc (r := r) (D := D) τ
  obtain ⟨y,ey,by'⟩ := mark_bc (r := s) (D := D) τ
  rw [← bx,← by',atMap_base]
  apply congrArg ((Xcurve s D).torsionCoeffBaseChange τ 2)
  apply intoFour_inj
  change intoFour _ (restrictTwo (matchFour h k hg) x) = _
  rw [restriction,ex,ey,matchMarked]
end
end CasselsRelations.Arith

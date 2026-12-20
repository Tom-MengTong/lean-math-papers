module

public import CasselsArithmetic.IndexTwo
public import CasselsArithmetic.RootTransport
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.FixingSubgroup

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {K : Type} [Field K] [CharZero K] (u : SeparableClosure K)
abbrev SplitField (u : SeparableClosure K) := IntermediateField.adjoin K ({u} : Set (SeparableClosure K))

theorem stabilizer (σ : AbsoluteGaloisGroup K) :
    σ ∈ (SplitField u).fixingSubgroup ↔ σ u = u := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · exact fun t => t u (IntermediateField.adjoin_simple_le_iff.mp le_rfl)
  intro a x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = u := hy
    exact a
  | algebraMap => exact σ.commutes _
  | add _ _ _ _ f g => rw [map_add,f,g]
  | mul _ _ _ _ f g => rw [map_mul,f,g]
  | inv _ _ f => rw [map_inv₀,f]

theorem split_inj {W : WeierstrassCurve K} [W.IsElliptic]
    (e : u^2 = 5) (P T : W.TorsionCoeff 2) (a : P ≠ 0) (b : T ≠ 0) (c : P ≠ T)
    (x : ∀ σ : AbsoluteGaloisGroup K, σ • P = P ↔ σ u = u)
    (t : ∀ σ : AbsoluteGaloisGroup K, σ • T = T)
    (ι : SeparableClosure K →ₐ[K] SeparableClosure (SplitField u)) :
    Function.Injective (W.torsionRes ι 2) := by
  intro z w q
  rw [← sub_eq_zero,← map_sub,W.torsionRes_eq_zero_iff ι (SplitField u).val,
    IntermediateField.fieldRange_val] at q
  have two (y : W.TorsionCoeff 2) : y+y = 0 := by
    rw [← two_smul ℕ]
    exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp y.property)
  have card : Nat.card (W.TorsionCoeff 2) = 4 := W.natCard_torsionCoeff (two_unit K)
  rw [← sub_eq_zero]
  apply index_two_inj two _ _ _ _ _ q
  · have move (g : AbsoluteGaloisGroup K) (hg : g ∉ (SplitField u).fixingSubgroup) :
        g u = -u := by
      have eq : (g u)^2 = u^2 := by rw [← map_pow,e,map_ofNat]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp eq).resolve_left (mt (stabilizer u g).mpr hg)
    intro g h ng nh
    apply (stabilizer u _).mpr
    change g (h u) = u
    rw [move h nh,map_neg,move g ng,neg_neg]
  · intro σ n y j
    exact four_boundary two card (mt (fun v => (stabilizer u σ).mpr ((x σ).mp v)) n) j
  · intro σ l y
    exact four_fixed two card σ P T a b c ((x σ).mpr ((stabilizer u σ).mp l)) (t σ) y

variable {r : Row} {D : ℕ} [(Xcurve r D).IsElliptic] {g : Closure} (h : Good r D) (hg : g^2 = 5)
def globalLabel (_h : Good r D) (hg : g^2 = 5) : (Xcurve r D).TorsionCoeff 2 :=
  ⟨(Xcurve r D).pointCoeffEquiv (pointAt (target_root r D g hg)), by
    rw [AddSubgroup.torsionBy.nsmul_iff,← map_nsmul,two_smul,pointAt_twice,map_zero]⟩

theorem label_stabilizer (σ : AbsoluteGaloisGroup ℚ) :
    σ • globalLabel h hg = globalLabel h hg ↔ σ g = g := by
  rw [← Subtype.val_inj,coe_smul_torsionCoeff]
  simp only [globalLabel,pointAt,smul_pointCoeffEquiv,Point.map_some,
    AddEquiv.apply_eq_iff_eq,Point.some.injEq,map_zero,and_true]
  have a : (r.W:Closure) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
  have b : (D:Closure) ≠ 0 := by exact_mod_cast h.d.ne'
  simp [targetX,a,b,map_ofNat]

include h hg in
theorem ordinary_res_inj (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (ι : SeparableClosure K →ₐ[K] SeparableClosure (SplitField (τ g))) :
    Function.Injective (((Xcurve r D)⁄K).torsionRes ι 2) := by
  let P := globalLabel h hg
  let T := ((Xcurve r D)⁄K).twoTorsionCoeff marked_smooth marked_y
  let A := atTwo τ (Xcurve r D)
  have n : P ≠ 0 := by
    intro eq
    have l : (Xcurve r D).pointCoeffEquiv (pointAt (target_root r D g hg)) = 0 :=
      congrArg Subtype.val eq
    exact pointAt_ne _ ((Xcurve r D).pointCoeffEquiv.injective (l.trans (map_zero _).symm))
  refine split_inj (τ g) (by rw [← map_pow,hg,map_ofNat]) (A P) T
    (fun q => n (A.injective (q.trans (map_zero _).symm)))
    (twoTorsionCoeff_ne_zero _ _ _) ?_ ?_ ?_ ι
  · obtain ⟨x,ex,bx⟩ := mark_bc (r := r) (D := D) τ
    intro f
    have l : P = x := A.injective (f.trans bx.symm)
    rw [← l] at ex
    have w := congrArg Subtype.val ex
    change (Xcurve r D).pointCoeffEquiv (pointAt (target_root r D g hg)) =
      (Xcurve r D).pointCoeffEquiv (.some 0 0 marked_smooth) at w
    rw [AddEquiv.apply_eq_iff_eq,pointAt,Point.some.injEq] at w
    exact (h.roots_ne hg).2 w.1
  · intro σ
    have t : σ • A P = A (absoluteGaloisGroupMap τ σ • P) :=
      ((Xcurve r D).torsionCoeffBaseChange_smul τ 2 σ P).symm
    rw [t,A.injective.eq_iff,label_stabilizer,← τ.injective.eq_iff]
    erw [absoluteGaloisGroupMap_commutes τ σ g]
    rfl
  · intro σ
    apply Subtype.ext
    rw [coe_smul_torsionCoeff,coe_twoTorsionCoeff,smul_basePointCoeff]

end
end CasselsRelations.Arith

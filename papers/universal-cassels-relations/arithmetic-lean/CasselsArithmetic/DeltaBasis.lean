module

public import CasselsArithmetic.DeltaMoving
public import CasselsArithmetic.DeltaFrame
public import CasselsArithmetic.DeltaPlace

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable [CharZero K] [X.IsElliptic] [Y.IsElliptic] [Z.IsElliptic]

theorem frame8 (e : Plane4 ≃+ X.TorsionCoeff 4) :
    ∃ A : Plane8 ≃+ X.TorsionCoeff 8, ∀ z, A (double z) = inc X (e z) := by
  apply plane_extension ((inc X).comp e.toAddMonoidHom) ((inc_inj X).comp e.injective)
  · exact X.natCard_torsionCoeff (by norm_num : IsUnit ((8:ℕ):K))
  · exact fun p => Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp p.property)
  · intro z
    obtain ⟨P,t⟩ := (X.kummerShortExact 2 (two_unit K)).proj_surjective (e z).val
    rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at t
    have k : (8:ℕ) • P = 0 := by
      rw [show (8:ℕ) = 4*2 by rfl,mul_smul,t]
      exact AddSubgroup.torsionBy.nsmul_iff.mp (e z).property
    exact ⟨⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩,Subtype.ext t⟩

theorem extend_eight (e : Plane4 ≃+ X.TorsionCoeff 4) (m : Mark X Y) :
    Nonempty (Eight m) := by
  obtain ⟨A,u⟩ := frame8 e
  obtain ⟨B,v⟩ := frame8 (e.trans m.f)
  refine ⟨⟨A.symm.trans B,fun z => ?_⟩⟩
  obtain ⟨q,rfl⟩ := e.surjective z
  rw [← u,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,v]
  rfl

variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]

theorem marked_eight (h : Good r D) (k : Good s D) (hg : g^2 = 5)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) :
    Nonempty (Eight (localize τ (rows h k hg))) :=
  extend_eight ((markedBasis h hg).equiv.trans (atFour τ _)) _

theorem quarter (w : X.TorsionCoeff 2) :
    ∃ P : X.TorsionCoeff 8, (4:ℕ) • P = inc X (up X w) := by
  obtain ⟨P,t⟩ := (X.kummerShortExact 4 (by norm_num)).proj_surjective w.val
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at t
  have k : (8:ℕ) • P = 0 := by
    rw [show (8:ℕ) = 2*4 by rfl,mul_smul,t]
    exact AddSubgroup.torsionBy.nsmul_iff.mp w.property
  exact ⟨⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩,Subtype.ext t⟩

omit [Y.IsElliptic] [Z.IsElliptic] in
theorem fixed_input (w : X.TorsionCoeff 2) (e : ∀ g : G, g • w = w)
    {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n) :
    ∃ (P : X.TorsionCoeff 8) (x : C) (a b : Lift x),
      (4:ℕ) • P = inc X (up X w) ∧ Projects P x ∧ a.onCurve m ∧ b.onCurve n ∧
      ∀ g : G, (diff a b).val g = bit M N g P := by
  obtain ⟨P,hP⟩ := quarter w
  obtain ⟨x,i⟩ := tame_input P (by
    intro g
    rw [hP,show g • inc X (up X w) = inc X (up X (g • w)) from rfl,e])
  obtain ⟨a,b,u,v,t⟩ := moving_diff M N i
  exact ⟨P,x,a,b,hP,i,u,v,t⟩

end Delta
end
end CasselsRelations.Arith

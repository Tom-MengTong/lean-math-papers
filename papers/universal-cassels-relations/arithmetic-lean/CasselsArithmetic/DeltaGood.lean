module

public import CasselsArithmetic.DeltaUnique
public import CasselsArithmetic.ScaleRemaining

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open ValuativeRel
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
   [IsNonarchimedeanLocalField K] {X Y Z : WeierstrassCurve K}
   [WeierstrassCurve.IsIntegral 𝒪[K] Y] [(integralModel 𝒪[K] Y).IsElliptic]
   {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {a : Lift x} {m : Mark X Y}

theorem silent (r : ((4:ℕ) : 𝓀[K]) ≠ 0) (h : a.onCurve m) :
    ∀ g ∈ inert K, a.a.val g = 0 := by
  obtain ⟨P,i⟩ := h
  have fix : (4:ℕ) • P ∈ H0 (AbsoluteGaloisGroup K) Y.PointCoeff := by
    apply (FixedPoints.mem_addSubgroup _ _ _).mpr
    intro g
    have d := AddSubgroup.torsionBy.nsmul_iff.mp (m.f (a.a.val g)).property
    rw [i,smul_sub,smul_comm (4:ℕ),sub_eq_zero] at d
    exact d
  obtain ⟨Q,hQ⟩ := Y.basePointEquivInvariants.surjective ⟨_,fix⟩
  have d : (4:ℕ) • P = Y.basePointCoeff Q :=
    (congrArg Subtype.val hQ).symm.trans (Y.coe_basePointEquivInvariants Q)
  rintro g ⟨σ,hσ,rfl⟩
  apply m.f.injective
  apply Subtype.ext
  rw [i,map_zero,AddSubgroup.coe_zero,sub_eq_zero]
  exact smul_pointCoeff_eq_self_of_mem_inertiaSubgroup r d hσ

variable [WeierstrassCurve.IsIntegral 𝒪[K] Z] [(integralModel 𝒪[K] Z).IsElliptic]
   {b : Lift x} {n : Mark X Z}

theorem silent_diff (r : ((4:ℕ) : 𝓀[K]) ≠ 0) (u : a.onCurve m)
    (v : b.onCurve n) : ∀ g ∈ inert K, (diff a b).val g = 0 := by
  intro g hg
  apply inj X
  rw [diff_eq,map_zero,silent r u g hg,silent r v g hg,sub_self]

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

theorem good_zero {A : WeierstrassCurve ℚ} [A.IsElliptic]
    [WeierstrassCurve.IsIntegral 𝒪[R] (A⁄R)] [(integralModel 𝒪[R] (A⁄R)).IsElliptic]
    {B D : WeierstrassCurve R}
    [WeierstrassCurve.IsIntegral 𝒪[R] B] [(integralModel 𝒪[R] B).IsElliptic]
    [WeierstrassCurve.IsIntegral 𝒪[R] D] [(integralModel 𝒪[R] D).IsElliptic]
    (hp : ¬ p ∣ 2) {i : Mark (A⁄R) B} {j : Mark (A⁄R) D}
    {z w : Z1 (AbsoluteGaloisGroup R) ((A⁄R).TorsionCoeff 2)}
    {c : Br R} (h : Value i j z w c)
    (y : H1pi _ _ w ∈ ((A⁄R).kummerMap 2 (two_unit R)).range) : c = 0 := by
  obtain ⟨a,b,u,v,rfl⟩ := h
  apply weil_kummer_zero _ _ _ _ y
  rw [inert_kummer _ (padic_residue_ne_zero hp) _ (padic_index A _ hp)]
  have t : ¬ p ∣ 4 := fun e => hp (Fact.out (p := p.Prime) |>.dvd_of_dvd_pow (n := 2) e)
  exact ⟨⟨_,silent_diff (padic_residue_ne_zero t) u v⟩,rfl⟩

end Delta
end
end CasselsRelations.Arith

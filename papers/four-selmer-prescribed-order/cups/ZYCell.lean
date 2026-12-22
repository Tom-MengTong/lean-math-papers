import ZWBits
import ZURes

/-! Evaluating a scalar H¹ class on an individual group element is
legitimate since μ₂ is fixed. This applies to the actual torsion
character used by the étale descent equivalence. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open Mixed BitHasse
local notation "C" => SeparableClosure ℚ
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "M" => KummerCoeff ℚ 2
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {a : ℚˣ}

theorem same_scalar (x y : Z1 G M) (e : H1pi _ _ x = H1pi _ _ y) (g : G) :
    x.val g = y.val g := by
  have h : H1pi _ _ (x-y) = 0 := sub_eq_zero.mpr e
  rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff] at h
  obtain ⟨u,i⟩ := h
  have z := i g
  rw [fixed_mu,sub_self] at z
  exact sub_eq_zero.mp z.symm

omit [W.IsElliptic] in
theorem char_at (f : W.TorsionCoeff 2 →+[G] M)
    (x : Z1 G (W.TorsionCoeff 2))
    (l : explicitCoeff1 _ _ f continuous_of_discreteTopology (H1pi _ _ x) = value a)
    (g : G) : Sees (K:=ℚ) g (algebraMap ℚ C a) (code ℚ (f (x.val g))) := by
  obtain ⟨y,e,k⟩ := scalar a
  rw [QuotientAddGroup.mk'_apply,explicitCoeff1_mk] at l
  have j := k g
  rw [label,←same_scalar _ y (l.trans e.symm) g] at j
  exact j

theorem character_test {e : ℚ} (hT : W.toAffine.Nonsingular e 0)
    (hψ : W.toAffine.polynomialY.evalEval e 0 = 0)
    (x : Z1 G (W.TorsionCoeff 2))
    (l : explicitCoeff1 _ _ (W.twoTorsionCharacter hT hψ (two_unit ℚ))
      continuous_of_discreteTopology (H1pi _ _ x) = value a)
    (g : G) : Sees (K:=ℚ) g (algebraMap ℚ C a)
      (test (W.twoTorsionCoeff_ne_zero hT hψ) (x.val g)) := by
  have j := char_at _ x l g
  rw [W.twoTorsionCharacter_eq_weilPairing] at j
  change Sees (K:=ℚ) g _ (ResiduePair.bit W (x.val g) (W.twoTorsionCoeff hT hψ)) at j
  rw [ResiduePair.symmetric,ResiduePair.bit_test (W.twoTorsionCoeff_ne_zero hT hψ)] at j
  exact j

#print axioms same_scalar
#print axioms character_test
end FourSelmer.Bridge

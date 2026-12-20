module

public import CasselsArithmetic.RationalInvariant
public import CasselsArithmetic.DeltaTotal
public import CasselsArithmetic.BitHasseSupport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ExactSum
open Delta _root_.NumberField IsDedekindDomain
set_option maxHeartbeats 1200000

def base (x : Br ℚ) : MS.LocalBr := fun v => brBaseChange ℚ (Loc v) x

theorem kill (x : Br ℚ) (h : ∀ v, (2:ℕ) • base x v = 0) : (2:ℕ) • x = 0 := by
  apply brLocalization_injective ℚ
  rw [map_zero]
  apply localization_zero
  intro v
  rw [map_nsmul]
  exact h v

theorem real_zero (x : Br ℚ) (v : InfinitePlace ℚ) :
    infiniteInvAt ℚ v x = 0 ↔ brBaseChange ℚ ℝ x = 0 := by
  refine ⟨fun h => ?_,fun h => infinite_inv_zero x h v⟩
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)
  exact brBaseChange_eq_zero_of_algHom e.toRingHom.toRatAlgHom
    ((infiniteInvAt_eq_zero_iff ℚ v x).mp h)

theorem finite_zero (c : MS.LocalBr) (p : Nat.Primes) :
    MS.finiteInv c p = 0 ↔ c (.finite p.val p.property) = 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact map_eq_zero_iff _ (invMap ℚ_[p.val]).injective

theorem binary {x y : AddCircle (1:ℚ)} (u : (2:ℕ) • x=0) (v : (2:ℕ) • y=0)
    (w : x=0 ↔ y=0) : x=y := by
  have f : y ∈ (ZMod.toRatAddCircle 2).range := by
    rw [ZMod.toRatAddCircle_range,AddSubgroup.torsionBy.nsmul_iff]
    exact v
  obtain ⟨z,rfl⟩ := f
  exact read_binary x z u (w.trans (map_eq_zero_iff _ (ZMod.toRatAddCircle_injective 2)))

theorem finite_eq (x : Br ℚ) (m : (2:ℕ) • x = 0) (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteInvAt ℚ v x = MS.finiteInv (base x) (primeIndex v) := by
  let p := primeIndex v
  let _ : Fact p.val.Prime := ⟨p.property⟩
  refine binary ((map_nsmul (finiteInvAt ℚ v) 2 x).symm.trans (by rw [m,map_zero])) ?_
    ((finite_inv_split x v).trans (finite_zero (base x) p).symm)
  exact (map_nsmul (invMap ℚ_[p.val]) 2 (base x (.finite p.val p.property))).symm.trans
    (by unfold base;erw [← map_nsmul,m,map_zero,map_zero])

theorem real_eq (x : Br ℚ) (m : (2:ℕ) • x = 0) (v : InfinitePlace ℚ) :
    infiniteInvAt ℚ v x = infinity (base x .real) := by
  refine binary ((map_nsmul (infiniteInvAt ℚ v) 2 x).symm.trans (by rw [m,map_zero])) ?_
    ((real_zero x v).trans (map_eq_zero_iff _ realInv_injective).symm)
  rw [← map_nsmul,base,← map_nsmul,m,map_zero,map_zero]

end ExactSum
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.BitHasseSupport
public import TauCeti.NumberTheory.QuadraticForm.Global.CohomologicalSymbol
public import TauCeti.NumberTheory.QuadraticForm.Global.SignPrescription

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame _root_.NumberField IsDedekindDomain

/-- A rational 2-torsion Brauer class split at infinity and wherever
the second argument is a square comes from a single cup product.
We only use the version with an empty real sign prescription. -/
theorem prescribe (x : Br ℚ) (b : ℚˣ) (kill : (2:ℕ) • x = 0)
    (real : brBaseChange ℚ ℝ x = 0)
    (t : ∀ p : Nat.Primes, IsSquare (algebraMap ℚ (Loc (.finite p.1 p.2)) (b:ℚ)) →
      brBaseChange ℚ (Loc (.finite p.1 p.2)) x = 0) :
    ∃ a : ℚˣ, x = kummerBrauerClass (-1) (.neg_one 0 (by decide)) b a := by
  let S := brauerSupport ℚ x
  have u : ∀ v ∈ S, ¬IsSquare (v.unitAtFinitePlace b) := by
    intro v h sq
    apply nonsquare_places x b t v h
    obtain ⟨z,e⟩ := sq
    refine ⟨z.val,?_⟩
    rw [← HeightOneSpectrum.unitAtFinitePlace_apply v b,e,Units.val_mul]
  obtain ⟨a,f,g⟩ := TauCeti.NumberField.QuadraticForm.exists_hilbertSymbol_eq_ite b S ∅
    u (by simp) (by simpa using even_places x kill real)
  refine ⟨a,sub_eq_zero.mp ?_⟩
  apply brLocalization_injective ℚ
  rw [map_zero]
  refine Prod.ext (DFinsupp.ext fun v => ?_) (funext fun w => ?_)
  · rw [brLocalization_fst_apply,Prod.fst_zero,DFinsupp.zero_apply,← finiteInvAt_eq_zero_iff,
      map_sub,sub_eq_zero,finiteInvAt_kummerBrauerClass]
    refine read_binary _ _ ((map_nsmul (finiteInvAt ℚ v) 2 x).symm.trans
      (by rw [kill,map_zero])) ?_
    rw [← hilbertSign_eq_one_iff,← hilbertSymbol_unitAtFinitePlace_eq_hilbertSign,
      hilbertSymbol_comm,f]
    by_cases h : v ∈ S
    · rw [ite_eq_left h]
      exact iff_of_false ((mem_brauerSupport ℚ).mp h) (by decide)
    rw [ite_eq_right h]
    exact iff_of_true (Classical.byContradiction fun e => h ((mem_brauerSupport ℚ).mpr e)) rfl
  rw [brLocalization_snd_apply,Prod.snd_zero,Pi.zero_apply,← infiniteInvAt_eq_zero_iff,
    map_sub,infinite_inv_zero x real w,infiniteInvAt_kummerBrauerClass]
  let j : {w : InfinitePlace ℚ // w.IsReal} := ⟨w,IsTotallyReal.isReal w⟩
  have e : infiniteHilbertInvariantAt ℚ j.val b a = 0 := by
    rw [← hilbertSign_eq_one_iff,← hilbertSymbol_unitAtRealPlace_eq_hilbertSign j,
      hilbertSymbol_comm,g]
    simp
  rw [e,map_zero,sub_zero]

end BitHasse
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.RationalInvariant

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace BitHasse
open Primes CasselsRelations.Frame NumberField IsDedekindDomain

theorem even_places (x : Br ℚ) (kill : (2:ℕ) • x = 0)
    (real : brBaseChange ℚ ℝ x = 0) : Even (brauerSupport ℚ x).card := by
  have z := sum_finite_inv x real
  rw [finsum_eq_sum_of_support_subset _ (s := brauerSupport ℚ x)
    (fun v hv => (mem_brauerSupport ℚ).2 hv)] at z
  have t : ∀ v ∈ brauerSupport ℚ x,
      finiteInvAt ℚ v x = ZMod.toRatAddCircle 2 1 := by
    intro v e
    refine read_binary _ _ ((map_nsmul (finiteInvAt ℚ v) 2 x).symm.trans
      (by rw [kill,map_zero])) ?_
    simp only [one_ne_zero,iff_false]
    exact (mem_brauerSupport ℚ).mp e
  rw [Finset.sum_congr rfl t,Finset.sum_const,← map_nsmul,
    map_eq_zero_iff _ (ZMod.toRatAddCircle_injective 2),nsmul_eq_mul,mul_one,
    ZMod.natCast_eq_zero_iff] at z
  exact even_iff_two_dvd.mpr z

theorem nonsquare_places (x : Br ℚ) (b : ℚˣ)
    (t : ∀ p : Nat.Primes, IsSquare (algebraMap ℚ (Loc (.finite p.1 p.2)) (b:ℚ)) →
      brBaseChange ℚ (Loc (.finite p.1 p.2)) x = 0)
    (v : HeightOneSpectrum (𝓞 ℚ)) (h : v ∈ brauerSupport ℚ x) :
    let _ : Algebra ℚ (v.adicCompletion ℚ) :=
      HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
    ¬IsSquare (algebraMap ℚ (v.adicCompletion ℚ) (b:ℚ)) := by
  intro _ a
  apply (mem_brauerSupport ℚ).mp h
  apply (finite_inv_split x v).mpr
  apply t
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv
  have u := a.map e
  rw [e.commutes] at u
  exact u

end BitHasse
end
end CasselsRelations.Arith

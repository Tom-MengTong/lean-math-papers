module

public import CasselsArithmetic.CofiniteInertia
public import CasselsArithmetic.CofiniteReduction

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ValuativeRel Filter
open ContCohomology
open scoped Topology

/-- For discrete coefficients, continuity at 1 suffices. The finite set
of exceptions works for every choice of localization maps. -/
theorem cofinite_silent {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [IsTopologicalAddGroup M]
    [DistribMulAction (AbsoluteGaloisGroup ℚ) M] (c : Z1 (AbsoluteGaloisGroup ℚ) M) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ τ : PadicSnap p.val, ∀ g ∈ inert ℚ_[p.val], c.val (absoluteGaloisGroupMap τ g) = 0 := by
  have h : c.val ⁻¹' {0} ∈ 𝓝 (1 : AbsoluteGaloisGroup ℚ) :=
    ((mem_Z1_iff.mp c.property).1.isOpen_preimage {0} (isOpen_discrete _)).mem_nhds
      (map_one_of_mem_Z1 c.property)
  exact cofinite_inertia h

variable (W : WeierstrassCurve ℚ) [W.IsElliptic] {m : ℕ}

omit [W.IsElliptic] in
theorem cofinite_torsion_inert (z : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff m)) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ τ : PadicSnap p.val, W.torsionRes τ m z ∈
        (silentMap ((W⁄ℚ_[p.val]).TorsionCoeff m) (inert ℚ_[p.val])).range := by
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    filter_upwards [cofinite_silent c] with p hp
    let : Fact p.val.Prime := ⟨p.property⟩
    intro τ
    erw [W.torsionRes_eq_explicitMap1 τ m, explicitMap1_mk]
    refine ⟨⟨cocyclesMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (W.torsionCoeffBaseChange τ m)
      continuous_of_discreteTopology (W.torsionCoeffBaseChange_smul τ m) c,?_⟩,rfl⟩
    intro g hg
    erw [cocyclesMap1_apply, hp τ g hg, map_zero]

/-- Every global torsion class satisfies the local Kummer condition at
almost every rational prime. This does not assume Selmer membership. -/
theorem cofinite_kummer (hm : m ≠ 0) (z : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff m)) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ τ : PadicSnap p.val, W.torsionRes τ m z ∈
        ((W⁄ℚ_[p.val]).kummerMap m (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm))).range := by
  filter_upwards [cofinite_good W, eventually_prime_away (m : ℤ) (by exact_mod_cast hm),
    cofinite_torsion_inert W z] with p good away res
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hi,he⟩ := good
  have k : ¬ p.val ∣ m := by exact_mod_cast away
  intro τ
  rw [inert_kummer _ (padic_residue_ne_zero k) _ (padic_index W _ k)]
  exact res τ

theorem cofinite_point_zero (hm : m ≠ 0) (z : H1 (AbsoluteGaloisGroup ℚ) (W.TorsionCoeff m)) :
    ∀ᶠ p : Nat.Primes in cofinite, letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ τ : PadicSnap p.val, W.pointRes τ
        (explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology z) = 0 := by
  filter_upwards [cofinite_kummer W hm z] with p hp
  let : Fact p.val.Prime := ⟨p.property⟩
  intro τ
  have k := hp τ
  rw [WeierstrassCurve.range_kummerMap, AddMonoidHom.mem_ker] at k
  exact (W.pointRes_torsionCoeffIncl τ m z).trans k

end
end CasselsRelations.Arith

import NACochain
import NYRam
open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Character

theorem eval_restrict (K : Type) [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K) (χ : X ℚ)
    (σ : AbsoluteGaloisGroup K) :
    eval K (restrict K τ χ) σ =
      kummerCoeffBaseChange 2 τ (eval ℚ χ (absoluteGaloisGroupMap τ σ)) := by
  obtain ⟨z,rfl⟩ := (uniqueCocycle ℚ).surjective χ
  change eval K (restrict K τ (H1pi _ _ z)) σ =
    kummerCoeffBaseChange 2 τ (eval ℚ (H1pi _ _ z) _)
  rw [eval_mk]
  let z' := cocyclesMap1 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 2)
    (AbsoluteGaloisGroup K) (KummerCoeff K 2)
    (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange 2 τ)
    continuous_of_discreteTopology (kummerCoeffBaseChange_smul 2 τ) z
  have f : restrict K τ (H1pi _ _ z) = H1pi _ _ z' :=
    explicitMap1_mk _ _ _ _ _ _ _ _ z
  rw [f,eval_mk]
  rfl

abbrev inertia (p : ℕ) [Fact p.Prime] :=
  (inertiaSubgroup ℚ_[p]).map (absoluteGaloisGroupRestrictEquiv ℚ_[p]).toMonoidHom

theorem ramifies (p : ℕ) [Fact p.Prime] (χ : X ℚ) :
    Ramified p χ ↔ ∃ σ ∈ inertia p, eval ℚ_[p] (loc ℚ_[p] χ) σ ≠ 0 := by
  let K := ℚ_[p]
  generalize h : loc ℚ_[p] χ = ψ
  unfold Ramified
  rw [h]
  obtain ⟨z,rfl⟩ := (uniqueCocycle ℚ_[p]).surjective ψ
  change explicitRes1 _ _ (inertia p) (H1pi _ _ z) ≠ 0 ↔
    ∃ σ ∈ inertia p, eval ℚ_[p] (H1pi _ _ z) σ ≠ 0
  rw [eval_mk]
  let z' := cocyclesMap1 (AbsoluteGaloisGroup ℚ_[p]) (KummerCoeff ℚ_[p] 2) (inertia p)
    (KummerCoeff ℚ_[p] 2) (ContinuousMonoidHom.subgroupSubtype (inertia p))
    (AddMonoidHom.id _) continuous_id (fun _ _ => rfl) z
  have f : explicitRes1 _ _ (inertia p) (H1pi _ _ z) = H1pi _ _ z' :=
    explicitRes1_mk _ _ _ z
  rw [f]
  have b : H1pi _ _ z' = 0 ↔ ∀ σ ∈ inertia p, z.val σ = 0 := by
    rw [show H1pi _ _ z' = 0 ↔ z'.val ∈ B1 _ _ from H1pi_eq_zero_iff,mem_B1_iff]
    constructor
    · rintro ⟨a,g⟩ σ j
      have v : σ • a - a = z.val σ := g ⟨σ,j⟩
      rw [mu2_smul_eq_self,sub_self] at v
      exact v.symm
    · intro t
      refine ⟨0,fun σ => ?_⟩
      rw [smul_zero,sub_self]
      exact (t σ σ.property).symm
  simp only [Ne,b,not_forall,exists_prop]

#print axioms eval_restrict
#print axioms ramifies
end FourSelmer.Character

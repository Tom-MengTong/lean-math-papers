import ActualRows

open TauCeti TauCeti.ContCohomology
namespace FourSelmer.Tier
variable {K : Type} [Field K] (W : WeierstrassCurve K) {ι : Type} {L : ι → Type}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type} {J : κ → Type} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

lemma forget_down (g : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 4)) :
    forget W 2 (down W g) = 2 • forget W 4 g := by
  rw [← forget_up, up_down, map_nsmul]

theorem lift_iff [W.IsElliptic]
    (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))
    (x : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff 2)) :
    x ∈ down W '' (sel W τ σ 4 : Set _) ↔
    x ∈ sel W τ σ 2 ∧ ∃ y ∈ localSha W τ σ, (2:ℕ) • y = forget W 2 x := by
  classical
  rw [sel_eq W τ σ 4,sel_eq W τ σ 2]
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨?_,_,hg,(forget_down W g).symm⟩
    change forget W 2 (down W g) ∈ localSha W τ σ
    rw [forget_down]
    exact (localSha W τ σ).nsmul_mem hg 2
  · rintro ⟨_,y,hy,h⟩
    have h4 : (4:ℕ) • y = 0 := by
      rw [show (4:ℕ) = 2*2 by decide,mul_smul,h,← map_nsmul,
        nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x,map_zero]
    have hy4 : y ∈ (forget W 4).range := by
      unfold forget
      rw [W.range_explicitCoeff1_torsionCoeffIncl 4 h₄,AddSubgroup.torsionBy.nsmul_iff]
      exact h4
    obtain ⟨g,hg⟩ := hy4
    have hdiff : x - down W g ∈ (W.kummerMap 2 h₂).range := by
      rw [W.range_kummerMap,AddMonoidHom.mem_ker]
      change forget W 2 _ = 0
      rw [map_sub,forget_down,hg,h,sub_self]
    obtain ⟨z,hz⟩ := hdiff
    refine ⟨W.kummerMap 4 h₄ z + g,?_,by rw [map_add,down_kummer W h₂ h₄,hz,sub_add_cancel]⟩
    have hz4 : W.kummerMap 4 h₄ z ∈ (W.kummerMap 4 h₄).range := ⟨z,rfl⟩
    rw [W.range_kummerMap,AddMonoidHom.mem_ker] at hz4
    change forget W 4 _ = 0 at hz4
    change forget W 4 _ ∈ localSha W τ σ
    rw [map_add,hz4,hg,zero_add]
    exact hy
#print axioms lift_iff
end FourSelmer.Tier

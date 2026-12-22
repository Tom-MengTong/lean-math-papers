import RankFactor
import ZeroRow
import ElementaryType
import FiniteType
noncomputable section
open scoped Classical

-- Use the same tower instances as the general descent theorem over K.
attribute [-instance] DivisionRing.toRatAlgebra
local instance : Algebra ℚ ℝ := DivisionRing.toRatAlgebra
open IsDedekindDomain
namespace FourSelmer.Family

theorem zero_iff_primary {p d N l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : d ≠ 0) (hdp : d < p) (hdN : d < N) (hf : Squarefree N)
    (ho : ¬ 2 ∣ N) (hpl : ¬ p ∣ l) (hpn : ¬ p ∣ N)
    {P M : ℚ} (hP : P = ↑(l*p) ∨ P = -↑(l*p)) (hM : M = N ∨ M = -(N:ℚ))
    (hs : P+M ≠ 0)
    (τ : (v : HeightOneSpectrum ℤ) →
      SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ))
    (σ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ)
    :
    letI := elliptic (d := (d:ℚ)) (by exact_mod_cast hd)
      (show P ≠ 0 by
        have hl : l ≠ 0 := fun e => hpl (by rw [e]; exact dvd_zero _)
        rcases hP with rfl|rfl <;> simp [hl,hp.ne_zero])
      (show M ≠ 0 by rcases hM with rfl|rfl <;> simp [hf.ne_zero]) hs
    let W := curve (d:ℚ) P M
    let ι := fun _ : Unit => σ
    AddGroup.FG W.toAffine.Point →
    Finite (W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) →
    ∃ r j : ℕ, j ≤ r ∧ Nat.card (W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) = 2^(r+2) ∧
    Nat.card ((Tier.down W) '' (Tier.sel W τ ι 4 : Set _)) = 4 * 2^j ∧
    (j = 0 ↔ Module.finrank ℤ W.toAffine.Point = 0 ∧
      Nonempty (GroupType.primary (Tier.localSha W τ ι) ≃+ (Fin r → ZMod 2))) ∧
    Nonempty ((Tier.sel W τ ι 4) ≃+ GroupType.shape (r+2-j) j) := by
  have hl : l ≠ 0 := fun e => hpl (by rw [e]; exact dvd_zero _)
  have hP' : P ≠ 0 := by rcases hP with rfl|rfl <;> simp [hl,hp.ne_zero]
  have hM' : M ≠ 0 := by rcases hM with rfl|rfl <;> simp [hf.ne_zero]
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have := elliptic hd' hP' hM' hs
  have he : Nat.card (Tier.sel (curve (d:ℚ) P M) τ (fun _ : Unit => σ) 2) =
      Nat.card ((curve (d:ℚ) P M).toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) :=
    Nat.card_congr (descent_equiv hd' hP' hM' hs τ σ).toEquiv
  obtain ⟨s,hs',h₁,h₂,h₃⟩ := triangular hp hp2 hd hdp hdN hf ho hpl hpn hP hM
  have : Fact p.Prime := ⟨hp⟩
  have : Fact s.Prime := ⟨hs'⟩
  dsimp only
  intro hfg hfin
  obtain ⟨r,j,hjr,hr,hj,hg⟩ := finite_type hp hp2 hd hdp hdN hf ho hpl hpn hP hM hs τ σ hfin
  refine ⟨r,j,hjr,hr,hj,?_,hg⟩
  have hr' := he.trans hr
  rw [Tier.sel_eq] at hr' hj
  let W := curve (d:ℚ) P M
  let S := Tier.localSha W τ (fun _ : Unit => σ)
  have ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4 := by
    rw [Nat.card_coe_set_eq]
    exact roots_four hd' hP' hM' hs
  let unit2 : IsUnit ((2:ℕ) : ℚ) := by norm_num
  let unit4 : IsUnit ((4:ℕ) : ℚ) := by norm_num
  let D := Tier.rows W unit2 unit4 S
  have hi := image_count D.k D.ker2 hd' hP' hM' hs (p:=p) (s:=s)
    (by rw [h₁]; decide) (by rw [h₂]; decide) (by rw [h₃]; decide)
  have hx := Tier.elementary_row W unit2 unit4 S ht hi hr' hj
  have : Finite (S.comap (Tier.forget W 2)) := Nat.finite_of_card_ne_zero (by rw [hr']; positivity)
  rw [GroupType.elementary_type, GroupType.finite_iff_rank_zero D.k D.ker2 ht hi] at hx
  exact hx

#print axioms zero_iff_primary
end FourSelmer.Family

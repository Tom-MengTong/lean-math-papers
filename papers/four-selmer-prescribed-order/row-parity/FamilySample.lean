import ZeroFamily
import GroupEvent
import ShaDouble
noncomputable section
open scoped Classical

-- Use the same tower instances as the general descent theorem over K.
attribute [-instance] DivisionRing.toRatAlgebra
local instance : Algebra ℚ ℝ := DivisionRing.toRatAlgebra
open IsDedekindDomain
namespace FourSelmer.Family

theorem valid_row {p d N l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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
    Sample.Row.valid
      { S₂ := W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)
        S₄ := Tier.sel W τ ι 4
        Sha := Tier.localSha W τ ι
        exponent := Tier.exponent_four W τ ι
        rank := Module.finrank ℤ W.toAffine.Point } := by
  have hl : l ≠ 0 := fun e => hpl (by rw [e]; exact dvd_zero _)
  have hP' : P ≠ 0 := by rcases hP with rfl|rfl <;> simp [hl,hp.ne_zero]
  have hM' : M ≠ 0 := by rcases hM with rfl|rfl <;> simp [hf.ne_zero]
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have := elliptic hd' hP' hM' hs
  dsimp only
  intro hfg hfin
  obtain ⟨r,j,hjr,hr,hj,hz,hg⟩ :=
    zero_iff_primary hp hp2 hd hdp hdN hf ho hpl hpn hP hM hs τ σ hfg hfin
  refine ⟨r,j,hjr,hr,hz,?_,hg⟩
  let W := curve (d:ℚ) P M
  let S := Tier.localSha W τ (fun _ : Unit => σ)
  have ht : Nat.card {x : W.toAffine.Point | (2:ℕ) • x = 0} = 4 := by
    rw [Nat.card_coe_set_eq]
    exact roots_four hd' hP' hM' hs
  rw [Tier.sel_eq] at hj
  have hu := Tier.rank_product W (by norm_num) (by norm_num) S ht hj
  intro hk he
  change Module.finrank ℤ W.toAffine.Point = 0 at hk
  change GroupType.elementary S at he
  have hv : Tier.twoOfFour S = {0} := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact he 2 y hy
    · rintro (rfl : x = 0)
      exact ⟨0,by simp,by simp⟩
  rw [hk,hv] at hu
  simpa using hu
#print axioms valid_row
end FourSelmer.Family

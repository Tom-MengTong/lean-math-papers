import ExistentialType
import FreshPrime
import DescentInput

noncomputable section
open scoped Classical

-- Use the same tower instances as the general descent theorem over K.
attribute [-instance] DivisionRing.toRatAlgebra
local instance : Algebra ℚ ℝ := DivisionRing.toRatAlgebra
open IsDedekindDomain
namespace FourSelmer.Family

/-- The pointwise group type in §2, with both signs permitted. Here l = |ℓ|.
No coprimality of d and N is assumed. Only finiteness of the explicit two-Selmer group is used. -/
theorem finite_type {p d N l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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
    Finite (W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) →
    ∃ r j : ℕ, j ≤ r ∧ Nat.card (W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)) = 2^(r+2) ∧
    Nat.card ((Tier.down W) '' (Tier.sel W τ ι 4 : Set _)) = 4 * 2^j ∧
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
  intro hfin
  have hfin' : Finite (Tier.sel (curve (d:ℚ) P M) τ (fun _ : Unit => σ) 2) :=
    Finite.of_injective (descent_equiv hd' hP' hM' hs τ σ).toEquiv
      (descent_equiv hd' hP' hM' hs τ σ).toEquiv.injective
  obtain ⟨r,j,hjr,hr,hj,hg⟩ :=
    Tier.some_type (curve (d:ℚ) P M) τ (fun _ : Unit => σ) (by norm_num) (by norm_num)
      (fun k hk => image_count k hk hd' hP' hM' hs (p:=p) (s:=s)
        (by rw [h₁]; decide) (by rw [h₂]; decide) (by rw [h₃]; decide)) hfin'
  exact ⟨r,j,hjr,he.symm.trans hr,hj,hg⟩

#print axioms finite_type
end FourSelmer.Family

import MarkedCurve
import FamilySample
import MatrixReadout

/-! For the signed affine curves in §2. The marked splitting supplies
finiteness. No separate finiteness or radical-size assumption is needed. -/
open FourSelmer.Chart
noncomputable section
open scoped Classical

-- Use the same tower instances as the general descent theorem over K.
attribute [-instance] DivisionRing.toRatAlgebra
local instance : Algebra ℚ ℝ := DivisionRing.toRatAlgebra
open IsDedekindDomain
namespace FourSelmer.Family

theorem matrix_row {Q : Type} [AddCommGroup Q] {a b n : ℕ}
    (i : Fin a ↪o Fin n) (j : Fin b ↪o Fin n) {p d N l : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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
    ∀ (m : Tier.marking W τ ι a b) (D : Character.PerfectQuotient (Tier.localSha W τ ι) Q),
    let d₀ : Frame n := ⟨a,b,i,j,m.form D⟩
    let x : Sample.Row :=
      { S₂ := W.toAffine.selmerGroup₂ ℤ (fun _ : Unit => ℝ)
        S₄ := Tier.sel W τ ι 4
        Sha := Tier.localSha W τ ι
        exponent := Tier.exponent_four W τ ι
        rank := Module.finrank ℤ W.toAffine.Point }
    d₀.records x ∧ (AddGroup.FG W.toAffine.Point → x.valid) := by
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
  intro m D
  have ht := Tier.marked_row (curve (d:ℚ) P M) τ (fun _ : Unit => σ)
    (by norm_num) (by norm_num) m D
    (fun k hk => image_count k hk hd' hP' hM' hs (p:=p) (s:=s)
      (by rw [h₁]; decide) (by rw [h₂]; decide) (by rw [h₃]; decide))
  refine ⟨⟨?_,ht.2⟩,fun hfg => ?_⟩
  · change Nat.log 2 (Nat.card ((curve (d:ℚ) P M).toAffine.selmerGroup₂ ℤ
      (fun _ : Unit => ℝ))) - 2 = a+b
    rw [← he]
    exact ht.1
  · exact valid_row hp hp2 hd hdp hdN hf ho hpl hpn hP hM hs τ σ hfg
      (Nat.finite_of_card_ne_zero (by rw [← he, m.two_size]; positivity))

#print axioms matrix_row
end FourSelmer.Family

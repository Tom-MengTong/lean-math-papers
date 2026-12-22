import LCMu

/-! Solve the two quadrics at a prime of distinct reductions.
Take d = 1/2 over the residue field so the shifts are U,V exactly. -/
open WeierstrassCurve.Affine FourSelmer.Place.Cover
open scoped Classical
noncomputable section
namespace FourSelmer.Family.Residue
variable {K : Type*} [Field K] [Fintype K] {U V a b c : K}

theorem odd_sol (h₂ : (2:K) ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0) (hs : U+V ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (h : IsSquare (a*b*c)) :
    Nonempty (Sol U V a b c) := by
  let d : K := 2⁻¹
  have hd : d ≠ 0 := inv_ne_zero h₂
  have eu : 2*d*U = U := by rw [show 2*d = 1 from mul_inv_cancel₀ h₂,one_mul]
  have ev : 2*d*V = V := by rw [show 2*d = 1 from mul_inv_cancel₀ h₂,one_mul]
  let _ := smooth h₂ hd hu hv hs
  let W := (curve d U V).toAffine
  have e := split h₂ hd hu hv hs
  obtain ⟨z,hz⟩ := e.make ha hb hc
  have hn : z ∈ W.normM.ker := (hz.norm e).1.mpr h
  have hr : z ∈ (μ (W:=W)).range := by rw [all_classes h₂ hd hu hv hs]; exact hn
  simpa only [eu,ev] using residue_sol h₂ hd hu hv hs z hz hr

#print axioms odd_sol
end FourSelmer.Family.Residue

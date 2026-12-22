import QPrime
import QSplit
/-! Uniform bound on the good squarefree factor. The twist multiplier
is arbitrary and stays a unit after CRT. -/
open Finset Real RML.ExpSum.Weil FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m : ℕ} {G : Rect}
private def Nice (m : ℕ) : Prop := ∀ (_ : NeZero m), Squarefree m → ∀ G : Rect,
    m.Coprime G.bad → ∀ r : ZMod m, IsUnit r → ∀ (c : Pt) (u : ℤ),
      ‖bulk r G c u‖ ≤ (m.divisors.card:ℝ) * (m:ℝ)^2 * √m

private lemma one_nice : Nice 1 := by
  intro _ _ G _ r _ c u
  have h : (univ:Finset (ZMod 1)ˣ) = {1} := by
    ext x; simp only [mem_univ,mem_singleton,true_iff]; exact Subsingleton.elim _ _
  rw [bulk,h,sum_singleton]
  simp [entry,fourGauss,pair,atom,ZMod.stdAddChar_apply,Circle.norm_coe]

private lemma power_nice (p e : ℕ) (hp : Nat.Prime p) (he : 0 < e) : Nice (p^e) := by
  by_cases h : e=1
  · rw [h,pow_one]
    have : Fact p.Prime := ⟨hp⟩
    intro _ _ G hc r hr c u
    exact prime_bound hc hr c u
  · intro _ hs
    exact False.elim (Nat.squarefree_iff_prime_squarefree.mp hs p hp
      (by rw [←sq]; exact pow_dvd_pow p (by omega)))

private lemma mul_nice (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (hc : m.Coprime n)
    (hM : Nice m) (hN : Nice n) : Nice (m*n) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro _ hs G hb r hr c u
  obtain ⟨h₁,h₂⟩ := (Nat.squarefree_mul hc).mp hs
  obtain ⟨h₃,h₄⟩ := Nat.coprime_mul_iff_left.mp hb
  have hL := hM inferInstance h₁ G h₃ _ (crt_local_left_isUnit hc hr) c u
  have hR := hN inferInstance h₂ G h₄ _ (crt_local_right_isUnit hc hr) c u
  rw [bulk_crt hc,norm_mul,hc.card_divisors_mul,Nat.cast_mul,Nat.cast_mul,
    Real.sqrt_mul (by positivity)]
  refine (mul_le_mul hL hR (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem square_bound [NeZero m] (hs : Squarefree m) (hc : m.Coprime G.bad)
    {r : ZMod m} (hr : IsUnit r) (c : Pt) (u : ℤ) :
    ‖bulk r G c u‖ ≤ (m.divisors.card:ℝ) * (m:ℝ)^2 * √m := by
  have h0 : Nice 0 := by intro h; exact False.elim (h.out rfl)
  exact Nat.recOnPosPrimePosCoprime (motive:=Nice) power_nice h0 one_nice mul_nice m
    inferInstance hs G hc r hr c u

#print axioms square_bound
end
end FourSelmer.Arc.Residue

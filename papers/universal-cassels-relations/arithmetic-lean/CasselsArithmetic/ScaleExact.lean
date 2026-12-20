module

public import CasselsArithmetic.ScaleInverse

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {I : Type} [Fintype I] {o : Old I} {S : Finset ℕ}

/-- At every finite place outside the batch the transported ordinary
Kummer image equals the new one, including at 2 and bad primes. -/
theorem finite_iff (v : covered o r) (t : Twist.Update D B S)
    (fixed : FixedPlaces (o.M*D) (∏ l ∈ S, l))
    {p : ℕ} [Fact p.Prime] (q : p ∉ S)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    (z : Plane.Coh ((E r D)⁄ℚ_[p]) 2) :
    carry h k hg τ z ∈ (ordMap (E r B) ℚ_[p]).range ↔ z ∈ (ordMap (E r D) ℚ_[p]).range := by
  by_cases old : p ∣ o.M*D
  · exact square_iff h k hg τ t.mul t.pos (fixed.finite p old) z
  refine ⟨?_,at_remaining h k hg v t old q τ z⟩
  have pr := (Fact.out : p.Prime)
  have a : ¬ p ∣ o.M := fun e => old (dvd_mul_of_dvd_left e _)
  have d : ¬ p ∣ D := fun e => old (dvd_mul_of_dvd_right e _)
  have j : ¬ p ∣ 40 := fun e => a (dvd_trans e o.dvd)
  have b : ¬p ∣ B := by rw [t.mul,pr.dvd_mul];exact not_or.mpr ⟨d,t.away pr q⟩
  intro hz
  have u := at_good k h hg (fun e => j (dvd_trans e (by decide)))
    (fun e => j (dvd_trans e (by decide))) (fun e => a (v p pr (Or.inl e)))
    (fun e => a (v p pr (Or.inr e))) b d τ _ hz
  rwa [carry_inverse] at u

theorem real_iff (t : Twist.Update D B S)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ) (z : Plane.Coh ((E r D)⁄ℝ) 2) :
    carry h k hg τ z ∈ (ordMap (E r B) ℝ).range ↔ z ∈ (ordMap (E r D) ℝ).range :=
  square_iff h k hg τ t.mul t.pos (Real.isSquare_iff.mpr (by exact_mod_cast t.pos.le)) z

end Signed
end
end CasselsRelations.Arith

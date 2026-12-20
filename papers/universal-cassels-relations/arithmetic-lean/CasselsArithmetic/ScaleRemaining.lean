module

public import CasselsArithmetic.ScaleGood
public import CasselsArithmetic.ScaleSilent

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed


variable {r : Row} {D B : ℕ} [(E r D).IsElliptic] [(E r B).IsElliptic]
    (h : Good r D) (k : Good r B) {g : Closure} (hg : g^2 = 5)

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

/-- Outside both discriminants ordinary Kummer images admit precisely
the representatives vanishing on inertia. -/
theorem at_good (p2 : ¬p ∣ 2) (p5 : ¬p ∣ 5)
    (pw : ¬p ∣ r.W.natAbs) (pn : ¬p ∣ r.N.natAbs) (pd : ¬p ∣ D) (pb : ¬p ∣ B)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R) :
    Preserves h k hg τ := by
  obtain ⟨i,e⟩ := good_outside (r := r) p2 p5 pw pn pd
  obtain ⟨j,t⟩ := good_outside (r := r) p2 p5 pw pn pb
  intro z
  unfold ordMap
  rw [inert_kummer _ (padic_residue_ne_zero p2) _ (padic_index (E r D) _ p2),
    inert_kummer _ (padic_residue_ne_zero p2) _ (padic_index (E r B) _ p2)]
  exact carry_silent _ _ z

variable {I : Type} [Fintype I] {o : Old I} {S : Finset ℕ}
    (v : covered o r) (t : Twist.Update D B S)

include v t in
theorem at_remaining (away : ¬ p ∣ o.M*D) (fresh : p ∉ S)
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure R) :
    Preserves h k hg τ := by
  have pr : p.Prime := Fact.out
  have a : ¬ p ∣ o.M := fun e => away (dvd_mul_of_dvd_left e _)
  have d : ¬ p ∣ D := fun e => away (dvd_mul_of_dvd_right e _)
  have j : ¬ p ∣ 40 := fun e => a (dvd_trans e o.dvd)
  refine at_good h k hg (fun e => j (dvd_trans e (by decide)))
    (fun e => j (dvd_trans e (by decide))) (fun e => a (v p pr (Or.inl e)))
    (fun e => a (v p pr (Or.inr e))) d ?_ τ
  rw [t.mul,pr.dvd_mul]
  exact not_or.mpr ⟨d,t.away pr fresh⟩

end Signed
end
end CasselsRelations.Arith

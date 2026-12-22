import PYWeak
import NYLabels

/-! Every tuple in Smith's fixed-local-character input occurs.
The statement uses genuine localization maps in Galois cohomology. -/
noncomputable section
open TauCeti TauCeti.ContCohomology Classical FourSelmer.Prescribe
namespace FourSelmer.Character
local instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

section
variable (K : Type) [Field K] [CharZero K]
attribute [local instance] DivisionRing.toRatAlgebra

lemma lift_cls (χ : X K) : ∃ u : Kˣ, cls K u = χ := by
  obtain ⟨u,h⟩ := kummerMap_surjective (two K) (Multiplicative.ofAdd χ)
  exact ⟨u,congrArg Multiplicative.toAdd h⟩

lemma realize (q : ℚˣ) (u : Kˣ)
    (h : IsSquare (algebraMap ℚ K q.val / u.val)) :
    loc K (cls ℚ q) = cls K u := by
  let τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K := IsSepClosed.lift
  refine (explicitMap1_kummerMap 2 τ (two ℚ) q).trans ?_
  exact (cls_eq K _ _).mpr h
end

lemma contains {B : ℕ} (n : B ≠ 0) :
    ∃ P : Finset Nat.Primes, ∀ p : Nat.Primes, p.val ∣ B → p ∈ P := by
  let f (x : ↥B.primeFactors) : Nat.Primes :=
    ⟨x.val,(Nat.mem_primeFactors.mp x.property).1⟩
  refine ⟨B.primeFactors.attach.image f,fun p h => ?_⟩
  let i : ↥B.primeFactors := ⟨p.val,Nat.mem_primeFactors.mpr ⟨p.property,h,n⟩⟩
  exact Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩

theorem tuple_surjective {B : ℕ} (n : B ≠ 0) : Function.Surjective (tuple B) := by
  rintro ⟨χ,g⟩
  obtain ⟨P,c⟩ := contains n
  obtain ⟨b,s⟩ := lift_cls ℝ χ
  have h (p : Nat.Primes) : ∃ u : PUnitAt p, ∀ t : p.val ∣ B, cls ℚ_[p.val] u = g p.val t := by
    by_cases f : p.val ∣ B
    · obtain ⟨u,r⟩ := lift_cls ℚ_[p.val] (g p.val f)
      exact ⟨u,fun _ => r⟩
    exact ⟨1,fun t => (f t).elim⟩
  choose a ha using h
  obtain ⟨q,u,v⟩ := prescribe P a b
  refine ⟨cls ℚ q,Prod.ext ((realize ℝ q b u).trans s) ?_⟩
  funext p hp e
  let i : Nat.Primes := ⟨p,hp.out⟩
  exact (realize ℚ_[p] q (a i) (v i (c i e))).trans (ha i e)

theorem all_labels {B : ℕ} (n : B ≠ 0) (t : Tuple B) :
    ∃ d : ℤ, Squarefree d ∧ tuple B (indexed d) = t := by
  obtain ⟨χ,rfl⟩ := tuple_surjective n t
  obtain ⟨d,rfl⟩ := equiv.surjective χ
  exact ⟨d.val,d.property,congrArg (tuple B) (indexed_eq d.property)⟩

#print axioms tuple_surjective
#print axioms all_labels
end FourSelmer.Character

import NHPlaces
import TauCeti.NumberTheory.NumberField.Global.Approximation.SquareClass

/-! Weak approximation in the completions used to label the Smith
cells. The finite list includes the dyadic place when 2 divides B. -/
noncomputable section
open IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open Classical
namespace FourSelmer.Prescribe

attribute [-instance] DivisionRing.toRatAlgebra
local instance prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
attribute [local instance] instAlgebraRatReal_matrixFamily
local instance (p : ℕ) [Fact p.Prime] : Algebra ℚ ℚ_[p] := DivisionRing.toRatAlgebra
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 80000

abbrev PUnitAt (p : Nat.Primes) := ℚ_[p.val]ˣ
abbrev Specs := HeightOneSpectrum (𝓞 ℚ)
local instance (v : Specs) : Algebra ℚ (v.adicCompletion ℚ) :=
  HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
abbrev spectrum : Nat.Primes ≃ Specs := (Rat.HeightOneSpectrum.primesEquiv (R:=𝓞 ℚ)).symm
abbrev Local (v : Specs) := (v.adicCompletion ℚ)ˣ

lemma push (p : Nat.Primes) (u : PUnitAt p) :
    ∃ a : Local (spectrum p), ∀ q : ℚˣ,
      IsSquare (algebraMap ℚ ((spectrum p).adicCompletion ℚ) q.val / a.val) →
        IsSquare (algebraMap ℚ ℚ_[p.val] q.val / u.val) := by
  let e := (Padic.adicCompletionEquiv (𝓞 ℚ) p).toAlgEquiv
  refine ⟨Units.map e.toMonoidHom u,fun q h => ?_⟩
  change IsSquare (algebraMap ℚ ((spectrum p).adicCompletion ℚ) q.val / e u.val) at h
  rw [←e.commutes,←map_div₀] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨e.symm z,?_⟩
  apply e.injective
  rw [map_mul,e.apply_symm_apply,hz]

theorem prescribe (P : Finset Nat.Primes) (a : ∀ p, PUnitAt p) (b : ℝˣ) :
    ∃ q : ℚˣ, IsSquare (algebraMap ℚ ℝ q.val / b.val) ∧
      ∀ p ∈ P, IsSquare (algebraMap ℚ ℚ_[p.val] q.val / (a p).val) := by
  choose u hu using fun p => push p (a p)
  let S := P.image spectrum
  let g := Equiv.piCongrLeft Local spectrum u
  let w : InfinitePlace ℚ := Classical.arbitrary _
  let t : {v : InfinitePlace ℚ // v.IsReal} := ⟨w,IsTotallyReal.isReal w⟩
  obtain ⟨q,i,j⟩ := exists_fieldUnit_isSquare_div_at_places (K:=ℚ)
    S {t} (fun v => g v.val) (fun _ => b)
  refine ⟨q,?_,?_⟩
  · have h := j ⟨t,Finset.mem_singleton_self _⟩
    have e : InfinitePlace.embedding_of_isReal t.property = algebraMap ℚ ℝ :=
      Subsingleton.elim _ _
    rwa [show InfinitePlace.embedding_of_isReal
      (⟨t,Finset.mem_singleton_self t⟩ : ↥({t}:Finset _)).val.property = _ from e] at h
  intro p hp
  apply hu p q
  have h := i ⟨spectrum p,Finset.mem_image_of_mem spectrum hp⟩
  change IsSquare (algebraMap ℚ ((spectrum p).adicCompletion ℚ) q.val / (g (spectrum p)).val) at h
  rw [show g (spectrum p) = u p from Equiv.piCongrLeft_apply_apply _ _ _ _] at h
  exact h

#print axioms prescribe
end FourSelmer.Prescribe

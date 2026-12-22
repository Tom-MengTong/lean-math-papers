import PAUniform
import XSParameters

/-! Converting the two explicit samples to the local parameters. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.PrimeSample
open FourSelmer.Pick

structure FixedChoice (a b : ℕ) : Prop where
  pos : 0 < a
  mod8 : a%8 = 1 ∨ a%8 = 7
  factors : ∀ q : ℕ, q.Prime → q ∣ a → q%8 = 3 ∨ q%8 = 5
  step : (a=1 ∧ b=2) ∨ ∃ v : ℕ, 2 ≤ v ∧ b=2^(2*v)

variable {a b c k p : ℕ} {X A : ℝ} {B P : Finset ℕ}

lemma FixedChoice.shift (f : FixedChoice a b) : Shift a b := by
  have h : ∃ w : ℕ, 1 ≤ w ∧ b = 2^w := by
    rcases f.step with ⟨_,e⟩|⟨v,h,e⟩
    · exact ⟨1,by decide,e⟩
    exact ⟨2*v,by omega,e⟩
  obtain ⟨w,hw,e⟩ := h
  refine ⟨f.pos,?_,?_,w,e⟩
  · rw [Nat.odd_iff]
    have := f.mod8
    omega
  rw [even_iff_two_dvd,e]
  exact pow_dvd_pow 2 hw

lemma gap : FixedChoice 1 2 :=
  ⟨by decide,by decide,fun q h e => False.elim (h.ne_one (Nat.eq_one_of_dvd_one e)),
    .inl ⟨rfl,rfl⟩⟩

lemma FixedChoice.application (f : FixedChoice a b) (hc : c=3 ∨ c=5)
    (hp : p ∈ fixed a b c X) : Application false a b p := by
  refine ⟨by exact_mod_cast f.shift.nonzero, ?_, by simp, fun _ =>
    ⟨by exact_mod_cast f.pos, f.mod8, f.factors, ?_⟩⟩
  · rw [((fixed_mem hc).mp hp).2.2.2.1]
    exact hc
  rcases f.step with ⟨rfl,rfl⟩|h
  · exact .inl ⟨rfl,rfl⟩
  exact .inr h

lemma Center.application (K : Center B k) (hk : 0 < k) (hc : c=3 ∨ c=5)
    (hp : p ∈ center B c k) : Application true (-1) k p := by
  obtain ⟨_,_,_,e,_,hj⟩ := (center_mem hc).mp hp
  refine ⟨by exact_mod_cast hk, e.symm ▸ hc, fun _ =>
    ⟨rfl,K.dvd8,fun r h u d => hj r (K.primes r h u d)⟩, by simp⟩

lemma Ready.supported {l n : ℤ} (r : Ready B P l n A X) : Supported B l n A X :=
  ⟨r.ne,r.slope,r.shift,r.factors⟩

#print axioms FixedChoice.application
#print axioms Center.application
#print axioms Ready.supported
end FourSelmer.PrimeSample

import MixedCode
import MixedPool
/-! The mixed Cassels rule on an admissible target gives the linear
extension to all formal columns, with the diagonal character exposed. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {n h a U : ℕ} {Q J : Finset ℕ} {m : List ℕ} {j k : ℤ}
    {e g : Point a} {v : Bit} {R : ℚ} [Fact a.Prime]

theorem MixedTangents.mixed (t : MixedTangents e R (modulus J) (sgn v))
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset)
    (hj : J ⊆ m.toFinset) (hy : Eligible J U)
    (hR : R = 2 * twist m * U ∨ R = -(2 * twist m * U))
    (hi : ∀ p : ℕ, ∀ [Fact p.Prime], ‖(e.N:ℚ_[p])‖ ≤ 1)
    (he : ‖(e.N:ℚ_[a])/a‖ = 1) (hg : ‖(g.N:ℚ_[a])/a‖ = 1)
    (hR' : e.N - g.N = R) (h : g.N*(k:ℚ) = e.N*(j:ℚ)) (hk : (k:ZMod a) ≠ 0)
    (hne : a ∈ J → (j:ZMod a) / (k:ZMod a) ≠ 1) (b : Choices) :
    v = mixedCode e b J ((j:ZMod a) / (k:ZMod a)) := by
  have h8 := H.eight a (from_tuple hm ha)
  have hB := ((H.in_tuple hm).restrict hj).sqfree.ne_zero
  have ho := mixed_away H hm ha hj hy hR
  apply Pick.sgn_inj
  rw [code_sign _ _ _ (fun q hq => (H.in_tuple hm _ (hj hq)).1.ne_zero)
    (fun _ => base_at _ (by omega) he) hne]
  refine t.from_ram b ho hi ?_
  split
  · next hJ =>
    exact MSite.ram h8 he hg hR' h hk (hne hJ) hB (dvd_prod_of_mem (fun q => q) hJ)
      (target_square_remove H hm ha hj hJ)
  · next hJ =>
    obtain ⟨s⟩ := t.available a
    exact ⟨s,s.trivial (Nat.cast_ne_zero.mpr hB) (target_square_other H hm ha hj hJ)⟩

#print axioms MixedTangents.mixed
end
end FourSelmer.Place

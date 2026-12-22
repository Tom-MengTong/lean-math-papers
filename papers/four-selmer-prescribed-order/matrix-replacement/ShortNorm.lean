import PerRow
import ShortBits

/-! The analytic input uses positive denominators bounded by E81.
Here the numerator and the correction are obtained before q is read. -/
open Finset FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {A U t h : ℕ} (d : Local A U) (f : Factors U t)

theorem short (hh : 1 ≤ h) (hA : (A:ℝ) ≤ cap h 160) (e : Bits (Fin t)) :
    ∃ P : Primitive (f.signed d e),
    normZ A (P.x,P.y) = (U:ℤ)*P.z^2 ∧ P.z ∈ Ioc 0 (ceiling h) ∧
    f.fac (e+actualBit d f P.toReduced) ∈ Ioc 0 (ceiling h) ∧
    f.fac (e+actualBit d f P.toReduced) ∣ P.g ∧ f.fac (e+actualBit d f P.toReduced) ∣ U := by
  obtain ⟨P⟩ := (f.signed d e).solution
  exact ⟨P,P.eq,small_factor hh P.pos P.zb hA,small_correction d f e P hh hA,
    (bounded_correction d f e P).2.1,f.dvd _⟩

#print axioms short
end
end FourSelmer.NormGrid

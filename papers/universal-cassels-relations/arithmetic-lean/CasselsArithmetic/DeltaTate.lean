module

public import CasselsArithmetic.BlockLocal

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace Delta
open CasselsRelations.Frame
/-- Parity of the component. The congruence is an input from the
Tate curve, not a consequence of good reduction or the marking. -/
theorem component (ν j a : ℤ) (h : 4*ν ∣ -2*j - 2*ν*a) :
    (j : F) = (ν : F) * (a : F) := by
  obtain ⟨k,e⟩ := h
  have eq : j = -(ν*a) - 2*(ν*k) := by linarith
  have neg (x : F) : -x = x := by revert x; decide
  rw [eq]
  push_cast
  rw [show (2:F) = 0 by decide,zero_mul,sub_zero,neg]

/-- The three smooth directions T, P and T+P, grouped by direction.
The integers a and z lift the two input bits. -/
theorem old_components (u v w i j k a z : ℤ) (a' z' : F)
    (t : 4*u ∣ -2*i - 2*u*a) (p : 4*v ∣ -2*j - 2*v*z)
    (q : 4*w ∣ -2*k - 2*w*(z+a)) :
    (i:F)*a' + (j:F)*z' + (k:F)*(z'+a') = Blocks42.old u v w z a z' a' := by
  rw [component _ _ _ t, component _ _ _ p, component _ _ _ q, Int.cast_add]
  rfl

end Delta
end
end CasselsRelations.Arith

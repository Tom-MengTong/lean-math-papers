module

public import CasselsArithmetic.TraceCriteria
public import CasselsArithmetic.UpperEntryFlip

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SquareTest
open Trace Primes CasselsRelations.Frame
variable {I : Type} [Fintype I] {g : Closure} (hg : g^2 = 5)
set_option maxHeartbeats 600000


/-- The actual quadratic subfield inside the selected separable closure. -/
def fieldOf (g : Closure) := IntermediateField.adjoin ℚ ({g} : Set Closure)

def root (g : Closure) : fieldOf g := ⟨g,IntermediateField.mem_adjoin_simple_self _ _⟩

include hg
theorem square_root : (root g)^2 = 5 := by
  apply Subtype.ext
  change (fieldOf g).val (root g ^ 2) = (fieldOf g).val 5
  rw [map_pow,map_ofNat]
  exact hg

theorem expand (z : fieldOf g) : ∃ x y : ℚ, (z:Closure) = (x:Closure)+g*y := by
  have mem : (z:Closure) ∈ Algebra.adjoin ℚ ({g} : Set Closure) := by
    rw [← IntermediateField.adjoin_toSubalgebra]
    exact z.property
  refine Algebra.adjoin_induction (p := fun v _ => ∃ x y : ℚ, v = (x:Closure)+g*y)
    ?_ ?_ ?_ ?_ mem
  · intro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    exact ⟨0,1,by simp⟩
  · intro u
    exact ⟨u,0,by simp⟩
  · rintro _ _ _ _ ⟨x,y,rfl⟩ ⟨v,w,rfl⟩
    exact ⟨x+v,y+w,by push_cast;ring⟩
  rintro _ _ _ _ ⟨x,y,rfl⟩ ⟨v,w,rfl⟩
  refine ⟨x*v+5*y*w,x*w+y*v,?_⟩
  push_cast
  linear_combination (y:Closure)*w*hg

theorem separate {x y : ℚ} (e : (x:Closure)+g*y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨σ,f⟩ := UpperEntry.flip hg
  have z := congrArg σ e
  rw [map_add,map_ratCast,map_mul,f,map_ratCast,map_zero] at z
  have x0 : (x:Closure) = 0 := by linear_combination (e+z)/2
  have k : g*(y:Closure) = 0 := by simpa [x0] using e
  have y0 := (mul_eq_zero.mp k).resolve_left (by intro h;rw [h] at hg;norm_num at hg)
  exact ⟨by exact_mod_cast x0,by exact_mod_cast y0⟩

end SquareTest
end
end CasselsRelations.Arith

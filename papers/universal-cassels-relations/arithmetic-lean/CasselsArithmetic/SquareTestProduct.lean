module

public import CasselsArithmetic.SquareTestField

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SquareTest
open Trace Primes CasselsRelations.Frame
variable {I : Type} [Fintype I] {g : Closure} (hg : g^2 = 5)
set_option maxHeartbeats 600000


include hg

/-- The rational-coordinate condition used in the computations agrees
with squareness of the product in the actual quadratic field. -/
theorem product (b : I → Row) :
    InField b 1 ↔ IsSquare (∏ i, rowVal (b i) (root g)) := by
  constructor
  · rintro ⟨x,y,q⟩
    exact ⟨(x:fieldOf g)+(root g)*y,by simpa [pow_two] using q (root g) (square_root hg)⟩
  rintro ⟨z,e⟩
  obtain ⟨A,B,h⟩ := Trace.coordinates b
  obtain ⟨x,y,j⟩ := expand hg z
  rw [h (root g) (square_root hg)] at e
  have p : (A:Closure)+g*B = ((x:Closure)+g*y)^2 := by
    have l := congrArg (fieldOf g).val e
    rw [map_add,map_intCast,map_mul,map_intCast,map_mul] at l
    rw [← j,pow_two]
    exact l
  have t : ((A-x^2-5*y^2:ℚ):Closure) + g*((B-2*x*y:ℚ):Closure) = 0 := by
    push_cast
    linear_combination p + (y:Closure)^2*hg
  obtain ⟨a,d⟩ := separate hg t
  refine ⟨x,y,?_⟩
  intro K _ _ u hu
  have a' : (A:K)-x^2-5*y^2=0 := by exact_mod_cast a
  have d' : (B:K)-2*x*y=0 := by exact_mod_cast d
  rw [h u hu,Int.cast_one,mul_one]
  linear_combination a' + u*d' - (y:K)^2*hu

end SquareTest
end
end CasselsRelations.Arith

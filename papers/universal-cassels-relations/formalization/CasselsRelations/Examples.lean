module

public import CasselsRelations.Certificates
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare

@[expose] public section

/-! The two strict inclusions witnessed in sections 5.1 and 5.2. The
mathematical tests use rational squares and the field Q[√5] directly.
No numerical rank calculation is an input. -/
namespace CasselsRelations.Examples
noncomputable section

abbrev K := QuadraticAlgebra ℚ 5 0

instance five : Fact (¬IsSquare (5 : ℚ)) := ⟨by norm_num⟩

def g : K := QuadraticAlgebra.omega

theorem root : g*g = 5 := by
  rw [g,QuadraticAlgebra.omega_mul_omega_eq_mk]
  rfl

def first : List Row := [⟨1,0,[],[]⟩, ⟨3,4,[11,11],[71]⟩]
def second : List Row := [⟨1,2,[101],[19]⟩, ⟨13,2,[101],[149]⟩]

theorem local_bits :
    293 % 40 = 13 ∧ (∀ r ∈ first, Certified r 293) ∧
    (11*113*271) % 40 = 13 ∧ ∀ r ∈ second, Certified r (11*113*271) := by
  have a : first.all (fun r => r.valid 293) = true := by decide +kernel
  have b : second.all (fun r => r.valid (11*113*271)) = true := by decide +kernel
  exact ⟨by decide,fun r hr => Row.certified (List.all_eq_true.mp a r hr),
    by decide,fun r hr => Row.certified (List.all_eq_true.mp b r hr)⟩

theorem first_gap :
    Oriented g first Finset.univ ∧ ¬ Final g first Finset.univ := by
  have N : (first.map Row.N).prod = 121 := by decide +kernel
  have Z : zprod first = (29,12) := by decide +kernel
  have W : (first.map (fun r => r.W.natAbs)).prod = 71 := by decide +kernel
  refine ⟨⟨⟨?_,?_⟩,?_⟩,fun h => ?_⟩
  · simpa [Index] using (show Even first.length by exact ⟨1,rfl⟩)
  · rw [← Int.cast_prod, prod_index first Row.N, N]
    exact ⟨11,by norm_num⟩
  · rw [prod_index first (fun r => zval g (r.A,r.B)), ← zprod_eval g root, Z]
    refine ⟨3 + 2*g,?_⟩
    simp only [zval, Int.cast_ofNat]
    linear_combination -4 * root
  · have hw := h.2
    rw [← Nat.cast_prod, prod_index first (fun r => r.W.natAbs), W] at hw
    norm_num at hw

/-- If (a+b√5)² = 909+404√5, then a² is either 505 or 404. -/
theorem nonsquare : ¬ IsSquare (zval g (909,404)) := by
  rintro ⟨z,h⟩
  have re := congrArg QuadraticAlgebra.re h
  have im := congrArg QuadraticAlgebra.im h
  norm_num [zval,g,QuadraticAlgebra.re_ofNat,QuadraticAlgebra.im_ofNat] at re im
  have h₁ : z.re^2 + 5*z.im^2 = 909 := by linarith
  have h₂ : z.re*z.im = 202 := by linarith
  have e : (z.re^2-505)*(z.re^2-404) = 0 := by
    linear_combination z.re^2 * h₁ - 5 * (z.re*z.im+202) * h₂
  rcases mul_eq_zero.mp e with a | a
  · exact (by norm_num : ¬ IsSquare (505:ℚ)) ⟨z.re, by rw [← sq,sub_eq_zero.mp a]⟩
  · exact (by norm_num : ¬ IsSquare (404:ℚ)) ⟨z.re, by rw [← sq,sub_eq_zero.mp a]⟩

theorem second_gap :
    EvenNorm second Finset.univ ∧ ¬ Oriented g second Finset.univ := by
  have N : (second.map Row.N).prod = 101*101 := by decide +kernel
  have Z : zprod second = (909,404) := by decide +kernel
  refine ⟨⟨?_,?_⟩,fun h => ?_⟩
  · simpa [Index] using (show Even second.length by exact ⟨1,rfl⟩)
  · rw [← Int.cast_prod, prod_index second Row.N, N]
    exact ⟨101,by norm_num⟩
  · have hz := h.2
    rw [prod_index second (fun r => zval g (r.A,r.B)), ← zprod_eval g root,Z] at hz
    exact nonsquare hz

end
end CasselsRelations.Examples

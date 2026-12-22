import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nonvanishing on the cover by coordinate signs. A zero of a
rational tangent line on its conic is its point of tangency. -/
namespace FourSelmer.Place
noncomputable section
namespace Cover
variable {K : Type*} [Field K] [CharZero K] {A a b N u v t : K}

omit [CharZero K] in
lemma pin (hA : A ≠ 0) (hn : N ≠ 0) (ha : a^2-A*b^2 = N)
    (hs : u^2-A*v^2 = N*t^2) (hz : a*u-A*b*v-N*t = 0) :
    u = a*t ∧ v = b*t := by
  have hc : a*v-b*u = 0 := by
    have hh : A*(a*v-b*u)^2 = 0 := by
      rw [show A*(a*v-b*u)^2 = (a*u-A*b*v)^2 - (a^2-A*b^2)*(u^2-A*v^2) by ring,
        sub_eq_zero.mp hz,ha,hs]
      ring
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left hA)
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination a*hz + A*b*hc - u*ha
  · apply mul_left_cancel₀ hn
    linear_combination b*hz + a*hc - v*ha

lemma sign (x y : K) (nz : x ≠ 0) : ∃ x' : K, x'^2 = x^2 ∧ x' ≠ y := by
  by_cases he : x = y
  · refine ⟨-x,neg_sq _,?_⟩
    intro h
    apply nz
    linear_combination (1/2)*he - (1/2)*h
  · exact ⟨x,rfl,he⟩

lemma second (hA : A ≠ 0) (hn : N ≠ 0) (ha : a^2-A*b^2 = N)
    (hs : u^2-A*v^2 = N*t^2) (hv : v ≠ 0) :
    ∃ v' : K, v'^2 = v^2 ∧ a*u-A*b*v'-N*t ≠ 0 := by
  obtain ⟨v',hsq,hv'⟩ := sign v (b*t) hv
  refine ⟨v',hsq,fun hz => hv' (pin hA hn ha ?_ hz).2⟩
  rwa [hsq]

lemma both (hA : A ≠ 0) (hn : N ≠ 0) (ha : a^2-A*b^2 = N)
    (hs : u^2-A*v^2 = N*t^2) (nz : u ≠ 0 ∨ v ≠ 0) :
    ∃ u' v' : K, u'^2 = u^2 ∧ v'^2 = v^2 ∧ a*u'-A*b*v'-N*t ≠ 0 := by
  rcases nz with hu|hv
  · obtain ⟨u',hsq,hu'⟩ := sign u (a*t) hu
    refine ⟨u',v,hsq,rfl,fun hz => hu' (pin hA hn ha ?_ hz).1⟩
    rwa [hsq]
  · obtain ⟨v',hsq,hv'⟩ := second hA hn ha hs hv
    exact ⟨u,v',rfl,hsq,hv'⟩

#print axioms pin
#print axioms both
end Cover
end
end FourSelmer.Place

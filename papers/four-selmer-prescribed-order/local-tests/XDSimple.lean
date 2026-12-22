import XDNear
import XDFeasible

/-! Two slots at distance of valuation one. We only use that the
first class is even. This handles all three slots colliding too. -/
namespace FourSelmer.Local
variable {p : ℕ} [Fact p.Prime] {x y z a b c U V : ℚ_[p]}

lemma even_square (h : IsSquare x) : x.valuation % 2 = 0 := by
  obtain ⟨y,rfl⟩ := h
  rw [←sq,Padic.valuation_pow,Nat.cast_ofNat]
  omega

lemma sq_val (ha : a ≠ 0) (hx : x ≠ 0) (h : IsSquare (a*x)) :
    x.valuation % 2 = a.valuation % 2 := by
  have e := even_square h
  rw [Padic.valuation_mul ha hx] at e
  omega

lemma dominant (hx : x ≠ 0)
    (h : U ≠ 0 → x.valuation < U.valuation) (e : y = x+U) :
    y ≠ 0 ∧ y.valuation = x.valuation := by
  rw [e]
  by_cases hu : U = 0
  · rw [hu,add_zero];exact ⟨hx,rfl⟩
  exact unique_min (h hu) hx

lemma above (hx : x ≠ 0)
    (h : U ≠ 0 → x.valuation + (if p = 2 then 3 else 1 : ℤ) ≤ U.valuation)
    (e : y = x+U) (hy : IsSquare (b*y)) : IsSquare (b*x) := by
  have yn := (dominant hx (fun hU => by have := h hU;split at this <;> omega) e).1
  exact sq_link yn hy (by rw [e];exact nearby hx h)

lemma Feasible.simple (h : Feasible U V a b c) (hp : p ≠ 2)
    (hu : U.valuation = 1) (ha : a.valuation % 2 = 0) :
    (b.valuation % 2 = 0 → IsSquare c) ∧
    (b.valuation % 2 = 1 → IsSquare (b*U)) := by
  have un : U ≠ 0 := by rintro rfl; simp at hu
  rcases h.chart with ⟨_,s,t⟩|⟨x,y,z,e,_,i,j,_⟩
  · have := even_square s
    exact ⟨fun _ => t,by omega⟩
  by_cases l : x ≠ 0 ∧ x.valuation < U.valuation
  · obtain ⟨h₁,h₂⟩ := dominant l.1 (fun _ => l.2) e
    have := sq_val h.ha l.1 i
    have := sq_val h.hb h₁ j
    exact ⟨fun _ => h.third (sq_join l.1 i (above l.1 (by rw [ite_eq_right hp];omega) e j)),by omega⟩
  have g (hx : x ≠ 0) : U.valuation < x.valuation := by
    have := sq_val h.ha hx i
    have := mt (And.intro hx) l
    omega
  rw [add_comm] at e
  obtain ⟨h₁,h₂⟩ := dominant un g e
  have := sq_val h.hb h₁ j
  refine ⟨by omega,fun _ => above un ?_ e j⟩
  rw [ite_eq_right hp]
  exact fun hx => g hx

#print axioms above
#print axioms Feasible.simple
end FourSelmer.Local

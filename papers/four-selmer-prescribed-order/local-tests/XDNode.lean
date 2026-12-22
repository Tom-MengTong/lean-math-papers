import XDSimple

/-! Necessity at a node at arbitrary depth. Only the unpaired
root has to be separated modulo the prime. -/
namespace FourSelmer.Local
variable {p : ℕ} [Fact p.Prime] {x y z a b c U V : ℚ_[p]}

lemma Feasible.total (h : Feasible U V a b c) :
    (a.valuation + b.valuation + c.valuation) % 2 = 0 := by
  have t := even_square h.norm
  rwa [Padic.valuation_mul (mul_ne_zero h.ha h.hb) h.hc,Padic.valuation_mul h.ha h.hb] at t

lemma Feasible.leading (h : Feasible U V a b c)
    (hx : x ≠ 0) (e : y = x+U) (f : z = x-V)
    (i : IsSquare (a*x)) (j : IsSquare (b*y)) (k : IsSquare (c*z))
    (hu : x.valuation < U.valuation) (hv : x.valuation < V.valuation) :
    a.valuation % 2 = 0 := by
  obtain ⟨yn,ey⟩ := dominant hx (fun _ => hu) e
  obtain ⟨zn,ez⟩ := dominant hx (U:=-V) (by rw [neg_val]; exact fun _ => hv) (y:=z) (by rw [f,sub_eq_add_neg])
  have := sq_val h.ha hx i
  have := sq_val h.hb yn j
  have := sq_val h.hc zn k
  have := h.total
  omega

theorem Feasible.node (h : Feasible U V a b c) (hp : p ≠ 2)
    (hu : 0 ≤ U.valuation) (hv : V.valuation = 0) (hn : V ≠ 0)
    (ha : a.valuation % 2 = 1) : IsSquare (c * -V) := by
  rcases h.chart with ⟨t,_,_⟩|⟨x,y,z,e,f,i,j,k⟩
  · have := even_square t
    omega
  rw [sub_eq_add_neg,add_comm] at f
  refine above (neg_ne_zero.mpr hn) ?_ f k
  rw [ite_eq_right hp,neg_val]
  intro hx
  have := sq_val h.ha hx i
  by_contra bad
  have := h.leading hx e (by rw [sub_eq_add_neg,add_comm];exact f) i j k (by omega) (by omega)
  omega

#print axioms Feasible.leading
#print axioms Feasible.node
end FourSelmer.Local

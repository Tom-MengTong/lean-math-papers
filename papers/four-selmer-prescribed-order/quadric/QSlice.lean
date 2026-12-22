import QCost
/-! Uniform class differences on the two pieces of the arc at each
fixed offset. The R⁴ choices of v cancel under normalization. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open scoped Classical
open Farey
variable {G : Rect} {N R : ℕ} [NeZero R]
def sliceCost (G : Rect) (R : ℕ) (q : Den G.P) (β : ℝ) :=
  base G R * Residue.rate q.val G.bad * (T G.P β)⁻¹

lemma bound_rest (h : G.Size) (M : ℕ) (q : Den G.P) (b : Bool) (j : ℕ)
    (s : Vec4 R) (g : Band G.P G.D q.val (offset M j b)) :
    ‖rest G M q b j s‖ ≤ ((R:ℝ)*q.val)^4 * sliceCost G R q (offset M j b) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun v _ => one_vector h M q b j s v g)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Vec4,Four,Fintype.card_prod,ZMod.card,Nat.cast_mul,sliceCost]
  exact le_of_eq (by ring)

lemma slice_cost (h : G.Size) (hn : 0 < N) (hr : G.reg R) {s t : Vec4 R}
    (hs : G.good s) (ht : G.good t) (q : Den G.P) (b : Bool)
    (j : ℕ) (hj : j ∈ range (N*G.P/q.val)) :
    ‖sliceSum (N*G.P^2) q b j (signal G (address s)) -
      sliceSum (N*G.P^2) q b j (signal G (address t))‖ ≤
      2 * sliceCost G R q (offset (N*G.P^2) j b) := by
  have hg := offset_band h hn q hj b
  have hw : 0 < ((R:ℝ)*q.val)^4 := by have := den_pos q; have := NeZero.pos R; positivity
  apply le_of_mul_le_mul_left _ hw
  have he := congrArg norm (slice_gap hr hs ht (N*G.P^2) q b j)
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
      norm_mul,targetPhase,norm_E,one_mul] at he
  rw [he]
  apply (norm_sub_le _ _).trans
  exact (add_le_add (bound_rest h _ _ _ _ s hg) (bound_rest h _ _ _ _ t hg)).trans_eq (by ring)

#print axioms slice_cost
end
end FourSelmer.Arc.Expand

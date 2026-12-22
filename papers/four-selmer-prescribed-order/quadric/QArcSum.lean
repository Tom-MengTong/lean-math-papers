import QSlice
/-! Sum the two half-arcs, then all denominators, keeping the
denominator weight rather than maximizing it. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open Farey
variable {G : Rect} {N R : ℕ} [NeZero R] {s t : Vec4 R}

def halfGap (G : Rect) (N : ℕ) (s t : Vec4 R) (q : Den G.P) (b : Bool) :=
  ∑ j ∈ range (N*G.P/q.val), (sliceSum (N*G.P^2) q b j (signal G (address s)) -
      sliceSum (N*G.P^2) q b j (signal G (address t)))

lemma half_le (h : G.Size) (hn : 0 < N) (hr : G.reg R)
    (hs : G.good s) (ht : G.good t) (q : Den G.P) (b : Bool) :
    ‖halfGap G N s t q b‖ ≤ 2 * (base G R * Residue.rate q.val G.bad) * (N * L G.P) := by
  unfold halfGap
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun j hj => slice_cost h hn hr hs ht q b j hj)).trans ?_
  simp only [sliceCost,←mul_assoc,←mul_sum]
  rw [mul_assoc _ (N:ℝ) (L G.P)]
  exact mul_le_mul_of_nonneg_left (offset_sum hn q b)
    (by have := base_nn h R; have := Residue.rate_nn q.val G.bad; positivity)

omit [NeZero R] in
lemma split_sweep (G : Rect) (N : ℕ) (s t : Vec4 R) :
    sweep G.P (N*G.P^2) (signal G (address s)) - sweep G.P (N*G.P^2) (signal G (address t)) =
     ∑ q : Den G.P, (halfGap G N s t q false + halfGap G N s t q true) := by
  rw [decomp,decomp,←sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [←sum_sub_distrib,halfGap,halfGap,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem all_arcs (h : G.Size) (hn : 0 < N) (hr : G.reg R) (hs : G.good s) (ht : G.good t) :
    ‖sweep G.P (N*G.P^2) (signal G (address s)) - sweep G.P (N*G.P^2) (signal G (address t))‖ ≤
      4 * base G R * (N * L G.P) * ∑ q : Den G.P, Residue.rate q.val G.bad := by
  rw [split_sweep,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  exact (norm_add_le _ _).trans ((add_le_add
    (half_le h hn hr hs ht q false) (half_le h hn hr hs ht q true)).trans_eq (by ring))

#print axioms all_arcs
end
end FourSelmer.Arc.Expand

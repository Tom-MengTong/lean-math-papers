import QGap
/-! Normalize the archimedean and complete-sum factors only after
removing all coincident frequencies. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
open scoped Classical
variable {G : Rect} {l R P D : ℕ} [NeZero l] [NeZero R] {β : ℝ}
def C₀ := 48 * (16384:ℝ)^4
def base (G : Rect) (R : ℕ) :=
  C₀ * (G.D:ℝ)^6 * R * (G.P:ℝ)^3 * L G.P^9

lemma base_nn (h : G.Size) (R : ℕ) : 0 ≤ base G R := by
  have hl : 0 < L G.P := zero_lt_one.trans_le (L_one (by have := h.big; omega))
  unfold base C₀; positivity

lemma combine_cost (h : G.Size) (l : ℕ) [NeZero l] (R : ℕ) (β : ℝ) :
    (3*L G.P*(4*(G.D:ℝ)^2*l^3*Residue.rate l G.bad)) *
       (factor G.P G.D β ^ 4 * (4 * gain G.P R l β)) =
      (l:ℝ)^4 * (base G R * Residue.rate l G.bad * (T G.P β)⁻¹) := by
  have hp : 0 < G.P := by have := h.big; omega
  have ht := T_pos G.P β
  have he : factor G.P G.D β ^ 4 =
      ((16384:ℝ)*G.P*(L G.P)^2*G.D)^4 / T G.P β ^ 2 := by
    have hz : factor G.P G.D β = 16384*G.P*(L G.P)^2*G.D / √(T G.P β) := by
      unfold factor amp
      ring
    rw [hz,div_pow,show √(T G.P β)^4 = (√(T G.P β)^2)^2 by ring,Real.sq_sqrt ht.le]
  rw [he,gain,base,C₀]
  field_simp
  ring

lemma off_sum (h : G.Size) (g : Band G.P G.D l β) (v : Vec4 R) :
    ∑ c : Vec4 l, ‖off G v c β‖ ≤ factor G.P G.D β ^ 4 * (4 * gain G.P R l β) := by
  apply le_trans _ (four h g v).rest
  apply sum_le_sum
  intro c _
  unfold off
  split <;> simp

open Farey
lemma one_vector (h : G.Size) (M : ℕ) (q : Den G.P) (b : Bool) (j : ℕ)
    (s v : Vec4 R) (g : Band G.P G.D q.val (offset M j b)) :
    ‖∑ c : Vec4 q.val, mark s v * trimmed M q b j (Residue.transform G c) *
        off G v c (offset M j b)‖ ≤
      (q.val:ℝ)^4 * (base G R * Residue.rate q.val G.bad * (T G.P (offset M j b))⁻¹) := by
  rw [←combine_cost h]
  refine (norm_sum_le _ _).trans ?_
  have hL := L_one g.pos
  have hL' : 0 < L G.P := by linarith
  have := Residue.rate_nn q.val G.bad
  apply le_trans _ (mul_le_mul_of_nonneg_left (off_sum h g v) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [norm_mul,norm_mul,mark_norm,one_mul]
  exact mul_le_mul_of_nonneg_right (Residue.cut_bound h M q b j _) (norm_nonneg _)

#print axioms one_vector
end
end FourSelmer.Arc.Expand

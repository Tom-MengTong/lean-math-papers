module

public import CasselsArithmetic.LocalPoint

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {r : Row} {D : ℕ}
theorem real_square {z : ℝ} (h : 0 ≤ z) : IsSquare z :=
  ⟨Real.sqrt z,by rw [← sq,Real.sq_sqrt h]⟩

theorem at_infinity (h : Good r D) {z : ℝ} (n : z ≠ 0) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    (hit (-2*coeffA r D) (coeffT r D) z ↔ 0 < z) ∧ hit (coeffA r D) (coeffB r D) z := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  have pos : 0 < (coeffT r D : ℝ) := by
    have := h.d
    have := h.n
    unfold coeffT
    push_cast
    positivity
  have aa : 0 ≤ (coeffA r D : ℝ) := by
    have e : 0 ≤ (r.a : ℝ) := by
      unfold Row.a
      push_cast
      nlinarith [sq_nonneg ((r.A:ℝ)+r.B),sq_nonneg (r.B:ℝ)]
    unfold coeffA
    push_cast
    positivity
  by_cases e : 0 < z
  · exact ⟨iff_of_true (hit_square n (real_square e.le)) e, hit_square n (real_square e.le)⟩
  have l : z < 0 := lt_of_le_of_ne (le_of_not_gt e) n
  constructor
  · rw [iff_false_intro e,iff_false]
    intro H
    have test := (hit_iff (a := -2*coeffA r D) (b := coeffT r D) n).mp H
    rcases test with (⟨y,f⟩|⟨y,f⟩|⟨x,nx,⟨y,f⟩,⟨u,g⟩⟩)
    · nlinarith
    · nlinarith [mul_neg_of_pos_of_neg pos l]
    · have xn : x < 0 := lt_of_le_of_ne (not_lt.mp (fun p => by
        nlinarith [mul_neg_of_pos_of_neg p l])) nx
      push_cast at g
      have t : 0 < x^2 + -2*(coeffA r D:ℝ)*x + (coeffT r D:ℝ) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos aa xn.le]
      nlinarith [mul_neg_of_neg_of_pos xn t]
  · have f := congrArg (fun x : ℚ => (x:ℝ)) (norm_relation r D)
    push_cast at f
    have bb : 0 ≤ (coeffB r D : ℝ) := by unfold coeffB;push_cast;positivity
    have ap : 0 < (coeffA r D : ℝ) := lt_of_le_of_ne aa (by intro k;rw [← k] at f;nlinarith)
    apply (hit_iff (a := coeffA r D) (b := coeffB r D) n).mpr
    refine Or.inr (Or.inr ⟨-(coeffA r D:ℝ)/2, by linarith,
      real_square (mul_nonneg_of_nonpos_of_nonpos (by linarith) l.le),
      real_square (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith))⟩)

end
end CasselsRelations.Arith

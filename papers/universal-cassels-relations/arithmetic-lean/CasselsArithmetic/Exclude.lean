module

public import CasselsArithmetic.NormParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

variable {a b : ℚ} [(model a b).IsElliptic] {z : ℚ_[p]}

theorem even_scale {k : R} (h : hit a b z) (pos : 0 < ‖k‖)
    (c : ‖(a:R)‖ ≤ ‖k‖) (d : ‖(b:R)‖ = ‖k‖^2) (e : EvenVal k) :
    EvenVal (p := p) z := by
  by_contra bad
  have n : (b:R) ≠ 0 := norm_pos_iff.mp (by rw [d];positivity)
  obtain ⟨x,w,t,u,v,g,y⟩ := odd_witness (a := a) (p := p) h ⟨k,d⟩ n bad
  have s := (odd_balance u v y pos (by rw [g,d]) c).1
  exact u ⟨e.choose,s.trans e.choose_spec⟩

theorem node_even (odd : 2 < p) (h : hit a b z)
    (unit : ‖(a:R)‖ = 1) (ns : ¬IsSquare (a:R))
    (le : ‖(b:R)‖ ≤ 1) (eb : EvenVal (b:R)) (nb : (b:R) ≠ 0) : EvenVal (p := p) z := by
  by_contra bad
  obtain ⟨x,w,t,u,v,g,y⟩ := odd_witness (a := a) (p := p) h eb nb bad
  have small {x w : R} (ox : ¬EvenVal x) (d : x*w = (b:R)) (q : t^2 = x+w+a) : ‖x‖ < 1 := by
    have hx := (odd_le ox (y := t) (b := w+a) (by rw [q,add_assoc])).trans
      (Padic.nonarchimedean _ _)
    rw [unit] at hx
    refine lt_of_le_of_ne ?_ (fun l => ox ⟨1,by simp [l]⟩)
    by_contra! lt
    have e := (le_max_iff.mp hx).resolve_right (not_le.mpr lt)
    rw [← d,norm_mul] at le
    nlinarith
  have s : ‖t^2-(a:R)‖ < ‖(a:R)‖ := by
    rw [y,add_sub_cancel_right,unit]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt (small u g y)
      (small v (by rw [mul_comm,g]) (by rw [add_comm w x,y])))
  have nz : t^2 ≠ 0 := by intro e;rw [e,zero_sub,norm_neg] at s;exact (lt_irrefl _ s)
  apply ns
  convert (show IsSquare (t^2) from ⟨t,sq _⟩).div (close_square odd s) using 1
  rw [div_div_eq_mul_div,mul_comm (_^2),mul_div_cancel_right₀ _ nz]

theorem inert_even (odd : 2 < p) (h : hit a b z)
    (c : ‖(a:R)‖ ≤ δ) (d : ‖(b:R)‖ = δ^2)
    (f : ‖(a:R)^2-4*b‖ = δ^2) (ns : ¬IsSquare ((a:R)^2-4*b)) :
    EvenVal (p := p) z := by
  have pos : 0 < δ := uniformizer_pos
  by_contra bad
  obtain ⟨x,w,t,u,v,g,y⟩ := odd_witness (a := a) (p := p) h ⟨(p:R),d⟩ (norm_pos_iff.mp (by rw [d];positivity)) bad
  obtain ⟨m,n⟩ := odd_balance u v y pos (by rw [g,d]) c
  have lt : ‖t^2‖ < δ := by
    refine lt_of_le_of_ne ?_ (fun eq => no_square_norm eq ⟨t,sq t⟩)
    rw [y]
    exact (Padic.nonarchimedean _ _).trans (max_le
      ((Padic.nonarchimedean _ _).trans (max_le m.le n.le)) c)
  have e : (2*x+(a:R))^2 - ((a:R)^2-4*b) = 4*x*t^2 := by rw [y,← g];ring
  have le : ‖(4:R)‖ ≤ 1 := by simpa using (Padic.norm_int_le_one (p := p) (4:ℤ))
  have s : ‖(2*x+(a:R))^2 - ((a:R)^2-4*b)‖ < ‖(a:R)^2-4*b‖ := by
    rw [e,norm_mul,norm_mul,m,f,sq δ]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left pos.le le)
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left lt pos)
  have nz : (2*x+(a:R))^2 ≠ 0 := by
    intro l;rw [l,zero_sub,norm_neg] at s;exact (lt_irrefl _ s)
  apply ns
  convert (show IsSquare ((2*x+(a:R))^2) from ⟨_,sq _⟩).div (close_square odd s) using 1
  rw [div_div_eq_mul_div,mul_comm (_^2),mul_div_cancel_right₀ _ nz]

end
end CasselsRelations.Arith

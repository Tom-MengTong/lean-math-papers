module

public import CasselsArithmetic.Many

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

/-- An even valuation, with the convention that zero is included. -/
def EvenVal (x : R) : Prop := ∃ t : R, ‖x‖ = ‖t‖^2

theorem sq_even {x : R} (h : IsSquare x) : EvenVal x := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t, by rw [norm_mul,sq]⟩

theorem EvenVal.div {x y : R} (h : EvenVal x) (g : EvenVal y) : EvenVal (x/y) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  exact ⟨u/v,by rw [norm_div,hu,hv,norm_div,div_pow]⟩

theorem uniform_odd {x : R} (e : ‖x‖ = δ) : ¬EvenVal x := by
  rintro ⟨u,hu⟩
  exact no_square_norm (p := p) (x := u^2) (by rw [norm_pow,← hu,e]) ⟨u,sq u⟩

theorem smaller_norm {x y : R} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  apply Padic.norm_eq_of_norm_sub_lt_right
  simpa using h

theorem odd_le {x y b : R} (odd : ¬EvenVal x) (eq : y^2 = x+b) :
    ‖x‖ ≤ ‖b‖ := by
  by_contra! h
  exact odd ⟨y,by rw [← norm_pow,eq,smaller_norm h]⟩

/-- Writing t=y/x and w=b/x gives t²=x+w+a. Both x and w
have odd valuation if the marked class does. -/
theorem odd_witness {a b : ℚ} [(model a b).IsElliptic] {z : R}
    (h : hit a b z) (eb : EvenVal (b:R)) (nb : (b:R) ≠ 0) (bad : ¬EvenVal z) :
    ∃ x w t : R, ¬EvenVal x ∧ ¬EvenVal w ∧ x*w = b ∧ t^2 = x+w+a := by
  have n : z ≠ 0 := fun e => bad (e.symm ▸ sq_even ⟨0,by simp⟩)
  rcases (hit_iff n).mp h with e|e|⟨x,nx,ex,y,eq⟩
  · exact (bad (sq_even e)).elim
  · exact (bad (by simpa [nb] using (sq_even e).div eb)).elim
  have ox : ¬EvenVal x := fun a => bad (by simpa [nx] using (sq_even ex).div a)
  have ow : ¬EvenVal ((b:R)/x) := fun a => ox (by simpa [div_div_eq_mul_div,nb] using eb.div a)
  refine ⟨x,(b:R)/x,y/x,ox,ow,by field_simp,?_⟩
  rw [div_pow,sq y,← eq]
  field_simp
  ring

theorem odd_balance {x w a t : R} (ox : ¬EvenVal x) (ow : ¬EvenVal w)
    (eq : t^2 = x+w+a) {m : ℝ} (p0 : 0 < m) (b : ‖x*w‖ = m^2) (c : ‖a‖ ≤ m) :
    ‖x‖ = m ∧ ‖w‖ = m := by
  have hx := (odd_le ox (y := t) (b := w+a) (by rw [eq,add_assoc])).trans (Padic.nonarchimedean _ _)
  have hw := (odd_le ow (y := t) (b := x+a) (by rw [eq,add_comm x w,add_assoc])).trans
    (Padic.nonarchimedean _ _)
  rw [norm_mul] at b
  have f : ‖x‖ ≤ m := by
    by_contra! lt
    have h := (le_max_iff.mp hx).resolve_right (not_le.mpr (c.trans_lt lt))
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg x)]
  have g := hw.trans (max_le f c)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left g (norm_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right f (norm_nonneg w)]

end
end CasselsRelations.Arith

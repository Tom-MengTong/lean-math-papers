module

public import CasselsArithmetic.FullSplit

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {K : Type} [Field K] [CharZero K] [DecidableEq K]
variable {a b : ℚ} [(model a b).IsElliptic] {z w : K}

/-- A scalar realized by the marked projection of a Kummer class. -/
def hit (a b : ℚ) [(model a b).IsElliptic] (z : K) : Prop :=
  ∃ v : Kˣ, (v:K) = z ∧ ∃ P : ((model a b)⁄K).toAffine.Point, project P = value v

theorem hit.mul (h : hit a b z) (h' : hit a b w) : hit a b (z*w) := by
  obtain ⟨u,rfl,P,e⟩ := h
  obtain ⟨v,rfl,Q,f⟩ := h'
  refine ⟨u*v,rfl,P+Q,?_⟩
  rw [show project (P+Q) = project P + project Q by simp [project],e,f]
  simp [value]

theorem hit.square_mul_iff (h : hit a b z) (n : w ≠ 0) (s : IsSquare (z*w)) :
    hit a b w := by
  obtain ⟨v,rfl,P,e⟩ := h
  exact ⟨Units.mk0 w n,rfl,P,e.trans ((value_eq_square _ _).mpr s)⟩

theorem hit_iff (n : z ≠ 0) : hit a b z ↔ IsSquare z ∨ IsSquare ((b:K)*z) ∨
    ∃ x : K, x ≠ 0 ∧ IsSquare (x*z) ∧ IsSquare (x*(x^2+(a:K)*x+(b:K))) := by
  let u := Units.mk0 z n
  constructor
  · rintro ⟨v,rfl,P,e⟩
    cases P with
    | zero =>
      left
      have e' : value v = value 1 := by
        change project (a := a) (b := b) (K := K) 0 = value v at e
        rw [← e];simp [project,value]
      simpa using (value_eq_square _ _).mp e'
    | some x y H =>
      rw [project_value,value_eq_square] at e
      by_cases t : x = 0
      · rw [coe_twoDescentUnit_some_of_eq _ _ _ _ t,evalEval_polynomialX_zero,neg_neg] at e
        exact Or.inr (Or.inl e)
      rw [coe_twoDescentUnit_some_of_ne _ _ _ _ t,sub_zero] at e
      refine Or.inr (Or.inr ⟨x,t,e,y,?_⟩)
      have f := H.1
      rw [equation_iff] at f
      change y^2 + algebraMap ℚ K 0*x*y + algebraMap ℚ K 0*y =
        x^3 + (a:K)*x^2 + (b:K)*x + algebraMap ℚ K 0 at f
      rw [map_zero] at f
      linear_combination -f
  · refine fun h => ⟨u,rfl,?_⟩
    rcases h with h|h|⟨x,t,e,y,f⟩
    · refine ⟨0,?_⟩
      rw [show project (a := a) (b := b) (K := K) 0 = value 1 by simp [project,value],
        value_eq_square,Units.val_one,one_mul]
      exact h
    · refine ⟨.some 0 0 marked_smooth,?_⟩
      rw [project_value,value_eq_square,coe_twoDescentUnit_some_of_eq _ _ _ _ rfl,
        evalEval_polynomialX_zero,neg_neg]
      exact h
    · have H : ((model a b)⁄K).toAffine.Nonsingular x y := by
        apply equation_iff_nonsingular.mp
        rw [equation_iff]
        change y^2 + algebraMap ℚ K 0*x*y + algebraMap ℚ K 0*y =
          x^3 + (a:K)*x^2 + (b:K)*x + algebraMap ℚ K 0
        rw [map_zero]
        linear_combination -f
      refine ⟨.some x y H,?_⟩
      rw [project_value,value_eq_square,coe_twoDescentUnit_some_of_ne _ _ _ _ t,sub_zero]
      exact e

theorem hit_five {k : K} (eq : (b:K) = 5*k^2) : hit a b (5:K) := by
  obtain ⟨v,e,f⟩ := project_zero (a := a) eq
  exact ⟨v,e,_,f⟩

theorem hit_square (n : z ≠ 0) (h : IsSquare z) : hit a b z :=
  (hit_iff n).mpr (Or.inl h)

end
end CasselsRelations.Arith

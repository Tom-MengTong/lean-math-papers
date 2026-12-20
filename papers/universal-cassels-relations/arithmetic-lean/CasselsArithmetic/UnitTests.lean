module

public import CasselsArithmetic.SplitFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

theorem EvenVal.mul {x y : R} (a : EvenVal x) (b : EvenVal y) : EvenVal (x*y) := by
  obtain ⟨u,e⟩ := a
  obtain ⟨v,f⟩ := b
  exact ⟨u*v,by rw [norm_mul,e,f,norm_mul,mul_pow]⟩

theorem EvenVal.congr {x y : R} (a : EvenVal x) (b : ‖x‖ = ‖y‖) : EvenVal y :=
  ⟨a.choose,b.symm.trans a.choose_spec⟩

theorem EvenVal.of_prod {x y : R} (n : x ≠ 0) (a : EvenVal x) (b : EvenVal (x*y)) :
    EvenVal y := by simpa [n] using b.div a

def UnitClass (z : ScalarH R) := ∃ v : Rˣ, z = value v ∧ EvenVal (v:R)

theorem unit_value (v : Rˣ) : UnitClass (value v) ↔ EvenVal (v:R) := by
  constructor
  · rintro ⟨u,e,b⟩
    exact EvenVal.of_prod u.ne_zero b (sq_even ((value_eq_square _ _).mp e.symm))
  exact fun h => ⟨_,rfl,h⟩

theorem UnitClass.sub {z w : ScalarH R} (a : UnitClass z) (b : UnitClass w) :
    UnitClass (z-w) := by
  obtain ⟨u,rfl,h⟩ := a
  obtain ⟨v,rfl,k⟩ := b
  have eq : -value v = value v := by
    have t : value v + value v = 0 := by
      rw [show value v + value v = value (v*v) by simp [value],value_zero_iff]
      exact ⟨_,rfl⟩
    exact (eq_neg_iff_add_eq_zero.mpr t).symm
  rw [sub_eq_add_neg,eq]
  exact ⟨u*v,by simp [value],h.mul k⟩

theorem gap_odd (odd : 2 < p) {x u v a : R}
    (unit : ‖u‖ ≤ 1) (gap : EvenVal (u-v))
    (node : ‖u-v‖ < 1 → ‖a‖ = 1 ∧ ¬IsSquare a ∧ ‖u-a‖ < 1)
    (n : x ≠ 0) (ev : EvenVal x) (b : IsSquare (x*(x-u)*(x-v))) : EvenVal (x-u) := by
  by_contra bad
  have n₁ : x-u ≠ 0 := by intro h;rw [h] at bad;exact bad (sq_even ⟨0,by simp⟩)
  have t : ¬EvenVal (x-v) := by
    intro q
    have l : EvenVal ((x-u)*(x-v)) :=
      EvenVal.of_prod n ev (by rw [← mul_assoc];exact sq_even b)
    by_cases h : x-v = 0
    · rw [sub_eq_zero.mp h] at bad
      exact bad (gap.congr (norm_sub_rev _ _))
    exact bad (EvenVal.of_prod h q (by rwa [mul_comm]))
  have eq : ‖x-u‖ = ‖x-v‖ := by
    rcases lt_trichotomy ‖x-u‖ ‖x-v‖ with lt|l|lt
    · have s : ‖x-v-(u-v)‖ < ‖x-v‖ := by simpa using lt
      exact (t (gap.congr (Padic.norm_eq_of_norm_sub_lt_left s).symm)).elim
    · exact l
    have s : ‖x-u-(v-u)‖ < ‖x-u‖ := by simpa using lt
    exact (bad (gap.congr ((norm_sub_rev u v).trans (Padic.norm_eq_of_norm_sub_lt_left s).symm))).elim
  have small : ‖x-u‖ < 1 := by
    refine lt_of_le_of_ne ?_ (fun j => bad ⟨1,by simp [j]⟩)
    by_contra! l
    exact bad (ev.congr (Padic.norm_eq_of_norm_sub_lt_right (by simpa using unit.trans_lt l)))
  have s : ‖u-v‖ < ‖x-v‖ := by
    have q := max_sub (x-v) (x-u)
    rw [show x-v-(x-u) = u-v by ring,eq,max_self] at q
    exact lt_of_le_of_ne q (fun l => t (gap.congr l))
  have c := close_square odd (x := x-u) (y := x-v) (by
    rw [show x-u-(x-v) = v-u by ring,norm_sub_rev];exact s)
  have nv : x-v ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt s)
  have sqx : IsSquare x := by
    convert b.div (c.mul (show IsSquare ((x-v)*(x-v)) from ⟨_,rfl⟩)) using 1
    field_simp
  obtain ⟨norma,ns,ua⟩ := node (s.trans (eq ▸ small))
  have q := close_square odd (x := x) (y := a) (by
    rw [norma,show x-a = x-u+(u-a) by ring]
    exact (Padic.nonarchimedean _ _).trans_lt (max_lt small ua))
  apply ns
  convert sqx.div q using 1
  rw [div_div_eq_mul_div,mul_comm,mul_div_cancel_right₀ _ n]
end
end CasselsRelations.Arith

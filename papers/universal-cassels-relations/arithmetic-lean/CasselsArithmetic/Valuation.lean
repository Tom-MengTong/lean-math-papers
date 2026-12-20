module

public import CasselsArithmetic.Units

@[expose] public section
/-! A direct local argument for exhaustion of the scalar image
at an odd prime of a squarefree twist. -/
namespace CasselsRelations.Arith
variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "δ" => ‖(p : ℚ_[p])‖

theorem uniformizer_pos : 0 < δ := by
  rw [Padic.norm_p]
  have := (Fact.out : p.Prime).pos
  positivity

theorem no_square_norm {x : R} (h : ‖x‖ = δ) : ¬IsSquare x := by
  rintro ⟨y,rfl⟩
  rw [norm_mul] at h
  have lt : ‖y‖ < 1 := by
    nlinarith [h.trans_lt Padic.norm_p_lt_one]
  have le : ‖y‖ ≤ δ := by
    rw [Padic.norm_p,← zpow_neg_one]
    exact (Padic.norm_le_pow_iff_norm_lt_pow_add_one y (-1)).mpr (by simpa using lt)
  nlinarith [norm_nonneg y,show 0 < δ from uniformizer_pos,show δ < 1 from Padic.norm_p_lt_one]

theorem close_square (odd : 2 < p) {x y : R} (h : ‖x-y‖ < ‖y‖) :
    IsSquare (x/y) := by
  have pos := (norm_nonneg _).trans_lt h
  have small : ‖x/y - 1‖ < 1 := by
    rw [div_sub_one (norm_pos_iff.mp pos),norm_div,div_lt_one pos]
    exact h
  have le : ‖x/y‖ ≤ 1 := by
    rw [norm_div,Padic.norm_eq_of_norm_sub_lt_right h,div_self pos.ne']
  let u : ℤ_[p] := ⟨x/y,le⟩
  have e : PadicInt.toZMod u = 1 := by
    have hu : ‖u - 1‖ < 1 := by
      rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_one]
      exact small
    rw [small_iff,map_sub,map_one,sub_eq_zero] at hu
    exact hu
  exact (unit_square odd (show PadicInt.toZMod u ≠ 0 by simp [e])).mpr (by simp [e])

theorem max_sub (x y : R) : ‖x-y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using Padic.nonarchimedean x (-y)

theorem root_norms {u v : R} (sm : ‖u+v‖ ≤ δ) (pr : ‖u*v‖ = δ^2) :
    ‖u‖ = δ ∧ ‖v‖ = δ := by
  rw [norm_mul] at pr
  have e : ‖u‖ = ‖v‖ := by
    by_contra ne
    have a : ‖u‖ ≤ δ := le_trans (le_of_not_gt (mt Padic.norm_eq_of_norm_add_lt_left ne)) sm
    have b : ‖v‖ ≤ δ := le_trans (le_of_not_gt (mt Padic.norm_eq_of_norm_add_lt_right ne)) sm
    have dp : 0 < δ := uniformizer_pos
    rcases lt_or_gt_of_ne ne with h|h
    · nlinarith [norm_nonneg u,mul_le_mul_of_nonneg_left b (norm_nonneg u)]
    · nlinarith [norm_nonneg v,mul_le_mul_of_nonneg_right a (norm_nonneg v)]
  rw [e] at pr ⊢
  have dp : 0 < δ := uniformizer_pos
  constructor <;> nlinarith [norm_nonneg v]

theorem cubic_classes (odd : 2 < p) {x u v : R} (nx : x ≠ 0)
    (nu : ‖u‖ = δ) (nv : ‖v‖ = δ) (uv : IsSquare (u*v))
    (eq : IsSquare (x*(x-u)*(x-v))) :
    IsSquare x ∨ IsSquare (x*u) := by
  have pos : 0 < δ := uniformizer_pos
  have u0 := norm_pos_iff.mp (nu.symm ▸ pos : 0 < ‖u‖)
  have v0 := norm_pos_iff.mp (nv.symm ▸ pos : 0 < ‖v‖)
  rcases lt_trichotomy ‖x‖ δ with lt|e|gt
  · left
    have a := close_square odd (x := x-u) (y := -u) (by simpa [nu] using lt)
    have b := close_square odd (x := x-v) (y := -v) (by simpa [nv] using lt)
    have s : IsSquare ((x-u)*(x-v)) := by
      convert (a.mul b).mul uv using 1
      field_simp
    convert eq.div s using 1
    have ux : x-u ≠ 0 := sub_ne_zero.mpr (fun h => lt.ne (h ▸ nu))
    have vx : x-v ≠ 0 := sub_ne_zero.mpr (fun h => lt.ne (h ▸ nv))
    field_simp
  · right
    by_cases a : ‖x-u‖ < ‖u‖
    · convert (close_square odd a).mul (show IsSquare (u*u) from ⟨u,rfl⟩) using 1
      field_simp
    by_cases b : ‖x-v‖ < ‖v‖
    · convert (close_square odd b).mul uv using 1
      field_simp
    have hu : ‖x-u‖ = δ :=
      le_antisymm (by simpa [e,nu] using max_sub x u) (nu ▸ le_of_not_gt a)
    have hv : ‖x-v‖ = δ :=
      le_antisymm (by simpa [e,nv] using max_sub x v) (nv ▸ le_of_not_gt b)
    have sq := eq.div (show IsSquare (x*x) from ⟨x,rfl⟩)
    exact False.elim (no_square_norm (by rw [norm_div,norm_mul,norm_mul,norm_mul,e,hu,hv]
                                         field_simp) sq)
  · left
    have a := close_square odd (x := x-u) (y := x) (by simpa [nu] using gt)
    have b := close_square odd (x := x-v) (y := x) (by simpa [nv] using gt)
    have s : IsSquare ((x-u)*(x-v)) := by
      convert (a.mul b).mul (show IsSquare (x*x) from ⟨x,rfl⟩) using 1
      field_simp
    have ux : x-u ≠ 0 := sub_ne_zero.mpr (fun h => gt.ne' (h ▸ nu))
    have vx : x-v ≠ 0 := sub_ne_zero.mpr (fun h => gt.ne' (h ▸ nv))
    convert eq.div s using 1
    field_simp

end CasselsRelations.Arith

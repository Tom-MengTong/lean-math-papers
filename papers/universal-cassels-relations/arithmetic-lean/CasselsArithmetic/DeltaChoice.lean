module

public import CasselsArithmetic.DeltaDefect

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
variable {K : Type} [Field K] {X Y Z : WeierstrassCurve K}
local notation "G" => AbsoluteGaloisGroup K
local notation "U" => UnitsCoeff K
local notation "C" => Z1 G (X.TorsionCoeff 2)

variable {m : Mark X Y} {n : Mark X Z} (M M' : Eight m) (N N' : Eight n)

/-- Changing the extension of the same marking to eight-torsion
moves a quarter by a two-torsion point. -/
theorem shift (P : X.TorsionCoeff 8) :
    ∃ u : X.TorsionCoeff 2, M'.A P = M.A (P + inc X (up X u)) := by
  let d := M.A.symm (M'.A P) - P
  have t : (2:ℕ) • d = 0 := by
    unfold d
    rw [smul_sub,← map_nsmul,← map_nsmul,show (2:ℕ) • P = inc X (half P) from rfl,
      M'.base,← M.base,AddEquiv.symm_apply_apply,sub_self]
  let u : X.TorsionCoeff 2 := ⟨d.val,AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [← AddSubgroup.coe_nsmul,t];rfl)⟩
  refine ⟨u,?_⟩
  change _ = M.A (P + d)
  rw [show P + d = M.A.symm (M'.A P) by unfold d;abel,AddEquiv.apply_symm_apply]

theorem change_action (P : X.TorsionCoeff 8)
    (fix : ∀ g : G, g • ((4:ℕ) • P) = (4:ℕ) • P) :
    ∃ u : X.TorsionCoeff 2, ∀ g : G,
      M'.action g P - M.action g P = inc X (up X (g • u - u)) := by
  obtain ⟨u,e⟩ := shift M M' P
  obtain ⟨x,i⟩ := tame_input P fix
  obtain ⟨a,_,t⟩ := eighth_lift M' i
  refine ⟨u,fun g => ?_⟩
  have j : M.A (M'.action g P - P) = M'.A (M'.action g P - P) := by
    rw [← t,M.base,M'.base]
  have v : M.A (M'.action g P - P) = M.A (M.action g P + inc X (up X (g • u)) -
      (P + inc X (up X u))) := by
    rw [j,map_sub,show M'.A (M'.action g P) = g • M'.A P from M'.A.apply_symm_apply _,
      e,map_sub,show inc X (up X (g • u)) = M.action g (inc X (up X u)) from
        (M.old g (up X u)).symm,← map_add (M.action g),
      show M.A (M.action g (P + inc X (up X u))) = g • M.A (P + inc X (up X u))
        from M.A.apply_symm_apply _]
  have q := M.A.injective v
  rw [map_sub,map_sub]
  calc
    _ = M'.action g P - P + P - M.action g P := by abel
    _ = _ := by rw [q]; abel

variable [CharZero K] [X.IsElliptic]
theorem change_defect (w : X.TorsionCoeff 2) (e : ∀ g : G, g • w = w) :
    ∃ u : X.TorsionCoeff 2, ∀ g : G,
      defect M' N' g w - defect M N g w = g • u - u := by
  obtain ⟨P,q⟩ := quarter w
  have fix (g : G) : g • ((4:ℕ) • P) = (4:ℕ) • P := by
    rw [q,show g • inc X (up X w) = inc X (up X (g • w)) from rfl,e]
  obtain ⟨u,t⟩ := change_action M M' P fix
  obtain ⟨v,i⟩ := change_action N N' P fix
  refine ⟨v-u,fun g => inj X (inc_inj X ?_)⟩
  rw [map_sub,map_sub,defect_at M' N' _ _ q,defect_at M N _ _ q,
    show g • (v-u) - (v-u) = (g • v - v) - (g • u - u) by rw [smul_sub];abel,
    map_sub,map_sub,← t,← i,gap,gap,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply]
  abel

theorem choice_class (w : X.TorsionCoeff 2) (e : ∀ g : G, g • w = w)
    (x y : C) (i : ∀ g, x.val g = defect M N g w)
    (j : ∀ g, y.val g = defect M' N' g w) :
    H1pi _ _ x = H1pi _ _ y := by
  obtain ⟨u,t⟩ := change_defect M M' N N' w e
  have z : H1pi _ _ (y-x) = 0 := by
    rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff]
    refine ⟨u,fun g => ?_⟩
    change g • u - u = y.val g - x.val g
    rw [i,j,t]
  exact (sub_eq_zero.mp (show H1pi _ _ y - H1pi _ _ x = 0 from z)).symm

end Delta
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.DeltaBasis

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

variable {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n)

theorem Eight.product (g h : G) (P : X.TorsionCoeff 8) :
    M.action (g*h) P = M.action g (M.action h P) := by
  change M.A.symm ((g*h) • M.A P) = M.A.symm (g • M.A (M.A.symm (h • M.A P)))
  rw [AddEquiv.apply_symm_apply,mul_smul]

theorem gap_product (g h : G) (P : X.TorsionCoeff 8) :
    gap M N (g*h) P = N.action g (gap M N h P) + gap M N g (M.action h P) := by
  simp only [gap,AddMonoidHom.sub_apply,map_sub,Eight.product]
  abel

variable [CharZero K] [X.IsElliptic]
def quarterOf (w : X.TorsionCoeff 2) := (quarter w).choose

theorem quarterOf_spec (w : X.TorsionCoeff 2) :
    (4:ℕ) • quarterOf w = inc X (up X w) := (quarter w).choose_spec

/-- The difference divided by four, computed inside actual eight-torsion.
No additive section of multiplication by four is required. -/
def defect (g : G) : X.TorsionCoeff 2 →+ X.TorsionCoeff 2 :=
  AddMonoidHom.mk' (fun w => bit M N g (quarterOf w)) (by
    intro x y
    apply inj X
    apply inc_inj X
    rw [map_add,map_add,read_bit,read_bit,read_bit,← map_add]
    apply gap_factors
    rw [smul_add,quarterOf_spec,quarterOf_spec,quarterOf_spec,map_add,map_add])

theorem defect_at (g : G) (w : X.TorsionCoeff 2) {P : X.TorsionCoeff 8}
    (e : (4:ℕ) • P = inc X (up X w)) :
    inc X (up X (defect M N g w)) = gap M N g P :=
  (read_bit M N g (quarterOf w)).trans (gap_factors M N g ((quarterOf_spec w).trans e.symm))

theorem defect_product (g h : G) (w : X.TorsionCoeff 2) :
    defect M N (g*h) w = g • defect M N h w + defect M N g (h • w) := by
  have e : (4:ℕ) • M.action h (quarterOf w) = inc X (up X (h • w)) := by
    rw [← map_nsmul,quarterOf_spec,M.old]
    rfl
  apply inj X
  apply inc_inj X
  rw [map_add,map_add,defect_at M N _ _ (quarterOf_spec w),gap_product,
    defect_at M N _ _ e,← defect_at M N _ _ (quarterOf_spec w),N.old]
  rfl

theorem lift_defect (w : X.TorsionCoeff 2) (e : ∀ g : G, g • w = w) :
    ∃ (P : X.TorsionCoeff 8) (x : C) (a b : Lift x),
      (4:ℕ) • P = inc X (up X w) ∧ Projects P x ∧ a.onCurve m ∧ b.onCurve n ∧
      ∀ g : G, (diff a b).val g = defect M N g w := by
  obtain ⟨P,x,a,b,r,s,t,u,v⟩ := fixed_input w e M N
  refine ⟨P,x,a,b,r,s,t,u,fun g => ?_⟩
  apply inj X
  apply inc_inj X
  rw [v,read_bit,defect_at M N _ _ r]

theorem defect_zero (g : G) (e : M.action g = N.action g) :
    defect M N g = 0 := by
  ext w : 1
  apply inj X
  apply inc_inj X
  rw [defect_at M N _ _ (quarterOf_spec w),gap,e,sub_self]
  simp

end Delta
end
end CasselsRelations.Arith

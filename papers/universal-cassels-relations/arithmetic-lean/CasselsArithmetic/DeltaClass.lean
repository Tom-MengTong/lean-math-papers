module

public import CasselsArithmetic.DeltaUnique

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
variable {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}

variable {x' : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
  {m : Mark X Y} {n : Mark X Z}

def plus (a : Lift x) (b : Lift x') : Lift (x+x') where
  a := a.a + b.a
  twice g := by simp only [AddSubgroup.coe_add,Pi.add_apply,smul_add,a.twice,b.twice,map_add]

theorem plus_curve {a : Lift x} {b : Lift x'} (u : a.onCurve m) (v : b.onCurve m) :
    (plus a b).onCurve m := by
  obtain ⟨P,i⟩ := u
  obtain ⟨Q,j⟩ := v
  refine ⟨P+Q,fun g => ?_⟩
  simp only [plus,AddSubgroup.coe_add,Pi.add_apply,map_add,i,j,smul_add]
  abel

theorem plus_diff (a b : Lift x) (u v : Lift x') :
    diff (plus a u) (plus b v) = diff a b + diff u v := by
  apply Subtype.ext
  funext g
  apply inj X
  simp only [AddSubgroup.coe_add,Pi.add_apply,map_add,diff_eq,plus]
  abel

theorem common_lift (P : X.TorsionCoeff 4)
    (e : ∀ g : G, g • ((2:ℕ) • P) - (2:ℕ) • P = up X (x.val g)) :
    ∃ a : Lift x, a.onCurve m ∧ a.onCurve n := by
  let b : Z1 G (X.TorsionCoeff 4) := ⟨fun g => g • P - P,mem_Z1_iff.mpr
    ⟨(continuous_id.smul continuous_const).sub continuous_const,by
      intro g h;dsimp only;rw [mul_smul,smul_sub];abel⟩⟩
  have t (g : G) : (2:ℕ) • b.val g = up X (x.val g) := by
    change (2:ℕ) • (g • P - P) = _
    rw [smul_sub,smul_comm (2:ℕ),e]
  refine ⟨⟨b,t⟩,⟨(m.f P).val,fun g => ?_⟩,⟨(n.f P).val,fun g => ?_⟩⟩
  · change (m.f (g • P - P)).val = _
    rw [map_sub,m.act,AddSubgroup.coe_sub,coe_smul_torsionCoeff]
  · change (n.f (g • P - P)).val = _
    rw [map_sub,n.act,AddSubgroup.coe_sub,coe_smul_torsionCoeff]

variable [CharZero K] [X.IsElliptic]

theorem trivial_lift (h : H1pi _ _ x = 0) : ∃ a : Lift x, a.onCurve m ∧ a.onCurve n := by
  rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff] at h
  obtain ⟨p,e⟩ := h
  obtain ⟨P,t⟩ := (X.kummerShortExact 2 (two_unit K)).proj_surjective p.val
  rw [WeierstrassCurve.kummerShortExact_proj,nsmulAddMonoidHom_apply] at t
  have four : (4:ℕ) • P = 0 := by
    rw [show (4:ℕ) = 2*2 by rfl,mul_smul,t]
    exact AddSubgroup.torsionBy.nsmul_iff.mp p.property
  let q : X.TorsionCoeff 4 := ⟨P,AddSubgroup.torsionBy.nsmul_iff.mpr four⟩
  have w : (2:ℕ) • q = up X p := Subtype.ext t
  apply common_lift q
  intro g
  rw [w,← e g,map_sub]
  rfl

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
theorem Value.congr {y y' : C} {c : Br K} (v : Value m n x y c)
    (j : H1pi _ _ x = H1pi _ _ x') (k : H1pi _ _ y = H1pi _ _ y') :
    Value m n x' y' c := by
  obtain ⟨a,b,i,l,rfl⟩ := v
  have eq : H1pi _ _ (x'-x) = 0 := by
    change H1pi _ _ x' - H1pi _ _ x = 0
    rw [j,sub_self]
  obtain ⟨d,u,v⟩ := trivial_lift (m := m) (n := n) eq
  have aux : Value m n (x+(x'-x)) y' (term y a b) := by
    refine ⟨plus a d,plus b d,plus_curve i u,plus_curve l v,?_⟩
    have z : diff d d = 0 := by
      apply Subtype.ext
      funext g
      apply inj X
      rw [diff_eq,sub_self]
      exact (map_zero _).symm
    rw [term,term,plus_diff,z,add_zero,k]
  rwa [add_sub_cancel] at aux

end Delta
end
end CasselsRelations.Arith

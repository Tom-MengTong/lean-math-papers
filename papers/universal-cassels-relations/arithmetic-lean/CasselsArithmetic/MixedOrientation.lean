module

public import CasselsArithmetic.MixedVolume

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "X" => Xcurve r D
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

theorem token_ne {x y : (Xcurve r D).TorsionCoeff 8} (p : (4:ℕ) • x = inc _ (up _ (T r D)))
    (q : (4:ℕ) • y = inc _ (up _ (globalLabel h hg))) :
    (4:ℕ) • volume (Xcurve r D) x y ≠ 0 := by
  intro e
  have z : (4:ℕ) • x = 0 := by
    apply (Xcurve r D).torsionCoeffWeilPairing_nondegenerate 8 (by norm_num)
    intro v
    change volume (Xcurve r D) ((4:ℕ) • x) v = 0
    rw [map_nsmul,AddMonoidHom.nsmul_apply,← map_nsmul]
    have t : (2:ℕ) • ((4:ℕ) • v) = 0 := by
      rw [← mul_smul]
      exact Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp v.property)
    let a : U := ⟨((4:ℕ) • v).val,AddSubgroup.torsionBy.nsmul_iff.mpr
      (by rw [← AddSubgroup.coe_nsmul,t];rfl)⟩
    have j : (4:ℕ) • v = inc _ (up _ a) := rfl
    rw [j]
    rcases span_axes h hg a with w|w|w|w <;>
      simp only [w,map_add,map_zero,← p,← q,map_nsmul,diag,smul_zero,e,zero_add]
  apply Tnz r D
  apply inj _
  apply inc_inj
  rw [← p,z,map_zero,map_zero]

theorem axis_eval {x y : (Xcurve r D).TorsionCoeff 8} (p : (4:ℕ) • x = inc _ (up _ (T r D)))
    (q : (4:ℕ) • y = inc _ (up _ (globalLabel h hg))) (v : U) :
    volume (Xcurve r D) (inc _ (up _ v)) y =
        (test (Pnz h hg) v).val • ((4:ℕ) • volume (Xcurve r D) x y) ∧
    volume (Xcurve r D) x (inc _ (up _ v)) =
        (test (Tnz r D) v).val • ((4:ℕ) • volume (Xcurve r D) x y) := by
  have a := test_ne (Pnz h hg) (Tnz r D) (axes h hg).symm
  have b := test_ne (Tnz r D) (Pnz h hg) (axes h hg)
  have c := (test_ker (Tnz r D) _).mpr (Or.inr rfl)
  have d := (test_ker (Pnz h hg) _).mpr (Or.inr rfl)
  rcases span_axes h hg v with rfl|rfl|rfl|rfl <;>
    simp only [map_add,map_zero,← p,← q,map_nsmul,diag,a,b,c,d,zero_add,add_zero,
      AddMonoidHom.add_apply,AddMonoidHom.nsmul_apply,AddMonoidHom.zero_apply,
      ZMod.val_one,ZMod.val_zero,zero_smul,one_smul,smul_zero,and_self]

theorem factors (v : U) {z t : V} (e : (4:ℕ) • z = (4:ℕ) • t) :
    volume (Xcurve r D) (inc _ (up _ v)) z = volume (Xcurve r D) (inc _ (up _ v)) t := by
  obtain ⟨w,u⟩ := quarter v
  rw [← u,map_nsmul,AddMonoidHom.nsmul_apply,AddMonoidHom.nsmul_apply,
    ← map_nsmul,← map_nsmul,e]

set_option maxHeartbeats 800000 in
theorem volume_gap (M : Eight (rows h h hg)) (N : Eight (rows h k hg))
    (σ : G) {x y z : V} (p : (4:ℕ) • x = inc _ (up _ (T r D)))
    (q : (4:ℕ) • y = inc _ (up _ (globalLabel h hg)))
    (i : (4:ℕ) • z = inc _ (up _ (σ • globalLabel h hg))) :
    volume (Xcurve r D) (inc _ (up _ (defect M N σ (T r D)))) z +
      volume (Xcurve r D) x (inc _ (up _ (defect M N σ (globalLabel h hg)))) = 0 := by
  obtain ⟨a,_⟩ := frame8 (markedBasis h hg).equiv
  have t : (4:ℕ) • M.action σ x = (4:ℕ) • x := by
    rw [← map_nsmul,p,M.old]
    exact congrArg (fun z => inc _ (up _ z)) (actionT (r := r) (D := D) σ)
  have u : (4:ℕ) • N.action σ y = (4:ℕ) • z := by
    rw [← map_nsmul,q,N.old,i]
    rfl
  rw [← factors _ u,anti _ x,← factors _ t,← anti _ (M.action σ x),defect_at M N σ _ p,
      defect_at M N σ _ q,gap,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,
      map_sub,AddMonoidHom.sub_apply,map_sub,volume_action M a,volume_action N a]
  abel

theorem diagonal_on (M : Eight (rows h h hg)) (N : Eight (rows h k hg))
    (σ : G) (e : σ g = g) :
    test (Pnz h hg) (defect M N σ (T r D)) = test (Tnz r D) (defect M N σ (globalLabel h hg)) := by
  obtain ⟨x,p⟩ := quarter (T r D)
  obtain ⟨y,q⟩ := quarter (globalLabel h hg)
  have z := volume_gap h k hg M N σ p q (z := y) (by rw [(label_stabilizer h hg σ).mpr e];exact q)
  rw [(axis_eval h hg p q _).1,(axis_eval h hg p q _).2] at z
  have n := token_ne h hg p q
  rcases binary (test (Pnz h hg) (defect M N σ (T r D))) with b|b <;>
    rcases binary (test (Tnz r D) (defect M N σ (globalLabel h hg))) with c|c <;>
    simp [b,c,ZMod.val_one,n] at z ⊢

end Mixed
end
end CasselsRelations.Arith

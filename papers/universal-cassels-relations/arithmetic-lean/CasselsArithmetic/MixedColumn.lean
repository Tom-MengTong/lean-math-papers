module

public import CasselsArithmetic.MixedOrbit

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
local notation "Y" => Xcurve s D

set_option maxHeartbeats 1200000 in
theorem read_one (M : Eight (rows h k hg))
    {R : (X).TorsionCoeff 8} (a : R+R = inc _ (oriented h hg))
    {σ : G} (e : σ g = g)
    {d : F} (t : σ • oriented h hg = signed d (oriented h hg)) :
    ∃ v, M.action σ R = signed d R + inc _ (up _ v) ∧
      Reads σ (H s D g) (d + test (Tnz r D) v) ∧
      Reads σ (H s D g - targetX s D g) (d + test (Pnz h hg) v) := by
  obtain ⟨v,i,p⟩ := signed_gap M R (oriented h hg) a σ d t
  obtain ⟨y,l,m⟩ := position k hg
  have w : (M.A R).val + (M.A R).val = (Y).pointCoeffEquiv (.some _ _ l) := by
    rw [← AddSubgroup.coe_add,← map_add,a,M.base]
    change (matchFour h k hg (oriented h hg)).val = _
    rw [aligned,m]
  refine ⟨v,i,?_,?_⟩
  · have z := read_value (Tnz s D) marked_smooth axis_point σ (map_zero σ) (M.A R) l w _ d p
    rwa [sub_zero,test_preserved _ (Tnz r D) _ (acrossT h k hg)] at z
  · have fix : σ (targetX s D g) = targetX s D g := by simp [targetX,e,map_ofNat]
    have z := read_value (Pnz k hg) (root_smooth (target_root s D g hg)) rfl
      σ fix (M.A R) l w _ d p
    rwa [test_preserved _ (Pnz h hg) _ (acrossP h k hg)] at z

theorem two_col {a b d : F} : d+a+(d+b) = b-a := by
  have u : ∀ a b d : F, d+a+(d+b) = b-a := by decide
  exact u _ _ _

set_option maxHeartbeats 1000000 in
theorem compare_column (M : Eight (rows h h hg)) (N : Eight (rows h k hg))
    {σ : G} (e : σ g = g) :
    Reads σ (H r D g * H s D g) (test (Tnz r D) (defect M N σ (T r D))) ∧
    Reads σ ((H r D g-targetX r D g)*(H s D g-targetX s D g))
      (test (Pnz h hg) (defect M N σ (T r D))) := by
  obtain ⟨d,t⟩ := stable h hg σ e
  obtain ⟨R,a⟩ := halve _ (oriented h hg)
  obtain ⟨v,i,p,q⟩ := read_one h h hg M a e t
  obtain ⟨u,j,m,n⟩ := read_one h k hg N a e t
  have f : (4:ℕ) • R = inc _ (up _ (T r D)) := by
    change ((2:ℕ)*2) • R = inc _ (intoFour _ ((X).twoTorsionCoeff (originX r D) (originY r D)))
    rw [mul_smul,two_smul,two_smul,a,← map_add,doubled,origin_into]
  have c : defect M N σ (T r D) = u-v := by
    apply inj _
    apply inc_inj
    rw [defect_at M N _ _ f,gap,AddMonoidHom.sub_apply,i,j,map_sub,map_sub,
      add_sub_add_left_eq_sub]
  rw [c,map_sub,map_sub,← two_col (d := d),← two_col (d := d) (a := test (Pnz h hg) v)]
  exact ⟨p.mul m,q.mul n⟩

end Mixed
end
end CasselsRelations.Arith

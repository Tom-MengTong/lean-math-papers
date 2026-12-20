module

public import CasselsArithmetic.UpperEntryHalf

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
open Delta Mixed
local notation "X" => Xcurve r D
local notation "Y" => Xcurve s D

set_option maxHeartbeats 1200000 in
theorem read_one (M : Eight (rows h k hg))
    {S : (X).TorsionCoeff 8} (a : S+S = inc _ (rad_data h hg).lift4)
    {σ : G} (e : σ g = g)
    {d : F} (t : σ • (rad_data h hg).lift4 = signed d (rad_data h hg).lift4) :
    ∃ v, M.action σ S = signed d S + inc _ (up _ v) ∧
      Mixed.Reads σ (Z s g * (s.W:Closure) * R D g) (d + test (Pnz h hg) v) := by
  obtain ⟨v,i,p⟩ := signed_gap M S (rad_data h hg).lift4 a σ d t
  have w : (M.A S).val + (M.A S).val = (Y).pointCoeffEquiv (rad_data k hg).liftPoint := by
    rw [← AddSubgroup.coe_add,← map_add,a,M.base]
    change (matchFour h k hg (rad_data h hg).lift4).val = _
    rw [matchFirst]; rfl
  have fix : σ (targetX s D g) = targetX s D g := by simp [targetX,e,map_ofNat]
  have z := read_value (Pnz k hg) (root_smooth (target_root s D g hg)) rfl
    σ fix (M.A S) (rad_data k hg).smoothHalf w _ d p
  rw [← first_sq s D hg,offset,test_preserved _ (Pnz h hg) _ (acrossP h k hg)] at z
  exact ⟨v,i,z⟩

set_option maxHeartbeats 1000000 in
theorem compare (M : Eight (rows h h hg)) (N : Eight (rows h k hg))
    {σ : G} (e : σ g = g) (u : σ (R D g) = R D g) :
    Mixed.Reads σ ((Z r g*(r.W:Closure))*(Z s g*(s.W:Closure)))
      (test (Pnz h hg) (defect M N σ (globalLabel h hg))) := by
  obtain ⟨d,t⟩ := stable h hg e u
  obtain ⟨S,a⟩ := halve _ (rad_data h hg).lift4
  obtain ⟨v,i,p⟩ := read_one h h hg M a e t
  obtain ⟨x,j,m⟩ := read_one h k hg N a e t
  have f : (4:ℕ) • S = inc _ (up _ (globalLabel h hg)) := by
    change ((2:ℕ)*2) • S = inc _ (intoFour _ (globalLabel h hg))
    rw [mul_smul,two_smul,two_smul,a,← map_add,Twist.label_four]
  have c : defect M N σ (globalLabel h hg) = x-v := by
    apply inj _
    apply inc_inj
    rw [defect_at M N _ _ f,gap,AddMonoidHom.sub_apply,i,j,map_sub,map_sub,
      add_sub_add_left_eq_sub]
  rw [c,map_sub,← two_col (d := d)]
  have n := p.mul m
  rw [mul_mul_mul_comm,← sq] at n
  exact n.unwrap u (rn hg h.d)

end UpperEntry
end
end CasselsRelations.Arith

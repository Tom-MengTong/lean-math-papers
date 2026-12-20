module

public import CasselsArithmetic.AbsolutePlus
public import CasselsArithmetic.AbsoluteZero
public import CasselsArithmetic.ExactSumAdd

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Absolute
open Delta FourLift Filter
variable {X : WeierstrassCurve ℚ} [X.IsElliptic] (τ : Places)
  {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "S" => X.selmerGroup (L := Loc) τ 2
local notation "QZ" => AddCircle (1:ℚ)
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {τ}
    {s t u : X.selmerGroup (L := Loc) τ 2} {v w : AddCircle (1:ℚ)}

theorem add_left (i : Evaluation τ s t v) (j : Evaluation τ u t w) :
    Evaluation τ (s+u) t (v+w) := by
  obtain ⟨x,y,f,c,a,b,l,rfl⟩ := i
  obtain ⟨x',y',g,d,a',b',l',rfl⟩ := j
  refine ⟨x+x',y,plus f g,c+d,?_,b,cells_left τ l l' (b.trans b'.symm),?_⟩
  · rw [map_add,a,a'];rfl
  · exact ExactSum.total_add (support τ b l) (support τ b' l')

theorem add_right (i : Evaluation τ s t v) (j : Evaluation τ s u w)
    (uniq : ∀ x y, Evaluation τ s u x → Evaluation τ s u y → x=y) :
    Evaluation τ s (t+u) (v+w) := by
  obtain ⟨x,y,f,c,a,b,l,rfl⟩ := i
  obtain ⟨y',e⟩ := QuotientAddGroup.mk'_surjective _ u.val
  obtain ⟨d,l'⟩ := cell_exists τ a f y'
  have z := uniq w (total d) j ⟨_,_,_,_,a,e,l',rfl⟩
  subst w
  refine ⟨x,y+y',f,c+d,a,?_,cells_right τ e l l',?_⟩
  · rw [map_add,b,show H1pi _ _ y' = u.val from e];rfl
  · exact ExactSum.total_add (support τ b l) (support τ e l')

theorem value_two (i : Evaluation τ s t v) : (2:ℕ) • v = 0 := by
  obtain ⟨x,y,f,c,_,b,l,rfl⟩ := i
  exact ExactSum.total_two (support τ b l) (cell_two l)

theorem unique (i : Evaluation τ s t v) (j : Evaluation τ s t w) : v=w := by
  have h := add_left i j
  have k : s+s = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.coe_add, AddSubgroup.coe_zero]
    obtain ⟨x,e⟩ := QuotientAddGroup.mk'_surjective _ s.val
    have l : x+x = 0 := by
      apply Subtype.ext
      funext g
      apply Subtype.ext
      exact (two_nsmul _).symm.trans (AddSubgroup.torsionBy.nsmul_iff.mp (x.val g).property)
    rw [← e,← map_add,l,map_zero]
  rw [k] at h
  exact add_right_cancel ((left_zero τ h).trans ((two_nsmul w).symm.trans (value_two j)).symm)

end Absolute
end
end CasselsRelations.Arith

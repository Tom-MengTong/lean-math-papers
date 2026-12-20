module

public import CasselsArithmetic.BitHasseFrame
public import CasselsArithmetic.BitHasseFive

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourLift
open Delta Mixed BitHasse Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure} [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "W" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 4
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "α" => test (Tnz r D)
local notation "β" => test (Pnz h hg)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

theorem distinct (v w : V) (u₁ : α v = α w) (u₂ : β v = β w) : v = w := by
  have a : α (v-w) = 0 := by rw [map_sub,u₁,sub_self]
  have b : β (v-w) = 0 := by rw [map_sub,u₂,sub_self]
  apply sub_eq_zero.mp
  exact ((test_ker _ _).mp a).resolve_right fun z =>
    (axes h hg) (((test_ker _ _).mp b).resolve_left
      (by rw [z];exact Tnz _ _) |>.symm.trans z)

theorem arrive (i j : F) : ∃ v : V, α v = i ∧ β v = j := by
  have t := test_ne (Pnz h hg) (Tnz r D) (axes h hg).symm
  have k := test_ne (Tnz r D) (Pnz h hg) (axes h hg)
  have y := (test_ker (Tnz r D) _).mpr (Or.inr rfl)
  have z := (test_ker (Pnz h hg) _).mpr (Or.inr rfl)
  rcases binary i with rfl|rfl <;> rcases binary j with rfl|rfl
  · exact ⟨0,map_zero _,map_zero _⟩
  · exact ⟨T₀,y,t⟩
  · exact ⟨P₀,k,z⟩
  exact ⟨T₀+P₀,by rw [map_add,y,k,zero_add],by rw [map_add,t,z,add_zero]⟩

theorem motion (s : G) (v : V) : α (s • v) = α v ∧
    β (s • v) = β v + label (five hg) s * α v := by
  have eq : (s g)^2 = g^2 := by rw [← map_pow,hg,map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
  · rw [fixed_actions h hg s e,(five_zero hg s).mpr e,zero_mul,add_zero]
    exact ⟨rfl,rfl⟩
  have l : label (five hg) s = 1 := by
    apply (binary _).resolve_left
    rw [five_zero,e]
    intro w
    have : g = 0 := by linear_combination -w / 2
    rw [this] at hg
    norm_num at hg
  have t := (test_ker (Tnz r D) _).mpr (Or.inr rfl)
  constructor
  · rcases span_axes h hg v with rfl|rfl|rfl|rfl <;>
      simp only [smul_add,actionT,swap h hg s e,map_add,t,smul_zero,zero_add]
  have k := first_test h hg v s e
  rw [map_add] at k
  rw [l,one_mul,← k,← add_assoc,add_comm (β v),add_assoc,twice,add_zero]

def basis (h : Good r D) (hg : g^2 = 5) :
    Axes ((Xcurve r D).TorsionCoeff 2) (five hg) where
  a := test (Tnz r D)
  b := test (Pnz h hg)
  onto := arrive h hg
  one := distinct h hg
  move_a s v := (motion h hg s v).1
  move_b s v := (motion h hg s v).2

end FourLift
end
end CasselsRelations.Arith

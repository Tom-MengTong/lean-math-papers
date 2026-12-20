module

public import CasselsArithmetic.DeltaTame
public import CasselsArithmetic.DeltaGood
public import CasselsArithmetic.DeltaClass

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

variable [CharZero K] [X.IsElliptic]
    {m : Mark X Y} {n : Mark X Z} (M : Eight m) (N : Eight n)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
/-- For the given representative itself, not just for the representative
produced by quartering the label. The two lifts are chosen together. -/
theorem evaluate (s : G) (neg : ∀ z : X.TorsionCoeff 4, s • z = -z)
    (index : (nsmulAddMonoidHom (α := X.toAffine.Point) 2).range.index =
      Nat.card (AddSubgroup.torsionBy X.toAffine.Point 2))
    (x : C) (hx : H1pi _ _ x ∈ (X.kummerMap 2 (two_unit K)).range) :
    ∃ a b : Lift x, a.onCurve m ∧ b.onCurve n ∧
      ∀ g : G, (diff a b).val g = defect M N g (x.val s) := by
  obtain ⟨w,u⟩ := rational_exhaust s neg index x hx
  obtain ⟨P,z,a,b,q,r,i,j,t⟩ := lift_defect M N (X.baseTorsionCoeff 2 w)
    (fun g => X.smul_baseTorsionCoeff g w)
  have e := (project_class w q r).trans u
  have es := (same_tame s neg e).symm.trans (tame_at s neg q r)
  have eq : H1pi _ _ (x-z) = 0 := sub_eq_zero.mpr e.symm
  obtain ⟨d,v,l⟩ := trivial_lift (m := m) (n := n) eq
  have aux : ∃ a' b' : Lift (z+(x-z)), a'.onCurve m ∧ b'.onCurve n ∧
      ∀ g : G, (diff a' b').val g = defect M N g (x.val s) := by
    refine ⟨plus a d,plus b d,plus_curve i v,plus_curve j l,fun g => ?_⟩
    have zero : diff d d = 0 := by
      apply Subtype.ext
      funext σ
      apply inj X
      rw [diff_eq,sub_self]
      exact (map_zero _).symm
    rw [plus_diff,zero,add_zero,t,es]
  rwa [add_sub_cancel] at aux

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℚ} [W.IsElliptic]
local notation "R" => ℚ_[p]
local notation "A" => (W⁄ℚ_[p])

/-- Evaluation of the invariant's Brauer class. The common inertia
action on eight-torsion implies unramifiedness of the resulting cocycle. -/
theorem local_value {B D : WeierstrassCurve R} [B.IsElliptic] [D.IsElliptic]
    {i : Mark A B} {j : Mark A D} (I : Eight i) (J : Eight j)
    (hp : ¬ p ∣ 2) (s : AbsoluteGaloisGroup R)
    (neg : ∀ z : (A).TorsionCoeff 4, s • z = -z)
    (agree : ∀ g ∈ inert R, I.action g = J.action g)
    (x y : Z1 (AbsoluteGaloisGroup R) ((A).TorsionCoeff 2))
    (hx : H1pi _ _ x ∈ ((A).kummerMap 2 (two_unit R)).range)
    (hy : point i y) (hz : point j y)
    {c : Br R} (e : Value i j x y c) :
    ∃ d : Z1 (AbsoluteGaloisGroup R) ((A).TorsionCoeff 2),
      (∀ g, d.val g = defect I J g (x.val s)) ∧ (∀ g ∈ inert R, d.val g = 0) ∧
      c = (A).torsionWeilBrauerPairing 2 (two_unit R) (H1pi _ _ d) (H1pi _ _ y) := by
  obtain ⟨a,b,u,v,t⟩ := evaluate I J s neg (padic_index W p hp) x hx
  obtain ⟨a',b',u',v',rfl⟩ := e
  refine ⟨diff a b,t,fun g h => ?_,independent u' v' u v hy hz⟩
  rw [t,defect_zero I J g (agree g h)]
  rfl

end Delta
end
end CasselsRelations.Arith

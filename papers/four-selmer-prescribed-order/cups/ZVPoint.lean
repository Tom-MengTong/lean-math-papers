import ZVHalf
import ZUChord

/-! The two-cover point produces a local Kummer lift. Its two
coordinates are computed on the stabilizer of the square root. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve WeierstrassCurve.Affine CasselsRelations.Arith
open Classical
namespace FourSelmer.Bridge
open Mixed Delta
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {T U V : X.TorsionCoeff 2} {e i j r c d : SeparableClosure K}
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
set_option maxHeartbeats 800000

theorem point_action (p : ∀ g : G, x.val g = select T (A.bit g))
    (t : Face T e) (E : Roots (X⁄L) e i j)
    (h : r^2-c^2 = i-e) (k : r^2-d^2 = j-e)
    (fr : ∀ g : G, g r = r) (fc : ∀ g : G, g c = eps (A.bit g)*c)
    (fd : ∀ g : G, g d = eps (A.bit g)*d) (g : G) :
    let P := X.pointCoeffEquiv (.some _ _ (E.nonsing h k))
    g • P - P = (x.val g).val := by
  dsimp only
  rw [p,smul_pointCoeffEquiv,Point.map_some]
  rcases bits (A.bit g) with z|z
  · rw [z,select,ite_eq_left rfl,AddSubgroup.coe_zero,sub_eq_zero]
    apply congrArg X.pointCoeffEquiv
    rw [Point.some.injEq]
    simp [cx,cy,t.fixed,fr,fc,fd,z]
  rw [z,select,ite_eq_right one_ne_zero,t.coord,sub_eq_iff_eq_add',←map_add,E.translate h k]
  apply congrArg X.pointCoeffEquiv
  rw [Point.some.injEq]
  simp [cx,cy,t.fixed,fr,fc,fd,z]

theorem from_chord (p : ∀ g : G, x.val g = select T (A.bit g))
    (t : Face T e) (u : Face U i) (v : Face V j)
    (E : Roots (X⁄L) e i j) (h : r^2-c^2 = i-e) (k : r^2-d^2 = j-e)
    (fr : ∀ g : G, g r = r) (fc : ∀ g : G, g c = eps (A.bit g)*c)
    (fd : ∀ g : G, g d = eps (A.bit g)*d) :
    ∃ f : Lift x, FromPoint f ∧
      Reads f A u.nz ((r+c)*(c+d)) ∧ Reads f A v.nz ((r+d)*(c+d)) := by
  obtain ⟨f,on,w⟩ := lift_point p (E.nonsing h k) (point_action p t E h k fr fc fd)
  exact ⟨f,on,by simpa only [cx_i h] using w u,by simpa only [cx_j k] using w v⟩

#print axioms from_chord
end FourSelmer.Bridge

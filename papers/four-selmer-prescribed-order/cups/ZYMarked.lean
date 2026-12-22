import ZYPole
import CVNonzero

/-! For classes of type W the missing coordinate is the root -2dP.
For Y it is the root 2dM. The root zero reads the index in both cases. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith
open scoped Classical
namespace FourSelmer.Bridge
open FourSelmer.Pick
variable {d P M U V : ℚ} {τ : QFinPlaces} {σ : QRealPlace} {b : ℕ}
    {X : WeierstrassCurve ℚ} [X.IsElliptic] [X.IsCharNeTwoNF]
    {z : Two X τ σ} {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "W" => Family.curve d P M

theorem frame_of_data (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    Frame W (-(2*d*P)) (2*d*M) 0 := by
  have n := mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hd
  refine ⟨rfl,rfl,?_,?_,?_,?_,(neg_ne_zero.mpr (mul_ne_zero n hp)).symm,
    (mul_ne_zero n hm).symm⟩
  · simp only [Family.curve];ring
  · simp only [Family.curve];ring
  · simp only [Family.curve];ring
  intro h
  exact mul_ne_zero n hs (by linear_combination h)

theorem from_class (h : H1pi _ _ x = z.val) :
    (explicit₂ X τ σ (Multiplicative.ofAdd z) : X.toAffine.M) =
      TwoDescent.cohomologicalMap X (two_unit ℚ) (Multiplicative.ofAdd (H1pi _ _ x)) := by
  rw [h]
  rfl

theorem w_axis (E : Frame X (-U) V 0) (h : H1pi _ _ x = z.val)
    (k : Represents z U V b 1 b) (d : b ≠ 0) :
    OnAxis x E.pole b := by
  obtain ⟨f,m,w,n,e⟩ := k
  simp only [Prod.mk.injEq] at e
  exact E.onAxis x (n.trans (from_class h)) w e.2.1 e.1 d

theorem y_axis (E : Frame X (-U) V 0) (h : H1pi _ _ x = z.val)
    (k : Represents z U V b b 1) (d : b ≠ 0) :
    OnAxis x E.flip.pole b := by
  obtain ⟨f,m,w,n,e⟩ := k
  simp only [Prod.mk.injEq] at e
  exact E.flip.onAxis x (n.trans (from_class h)) w e.2.2 e.1 d

#print axioms from_class
#print axioms w_axis
#print axioms y_axis
end FourSelmer.Bridge

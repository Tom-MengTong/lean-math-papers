import NWLine
import NXClass

/-! A single model per rational squareclass, with the twist
identity checked at the original integer, not only its representative. -/
open TauCeti WeierstrassCurve
open scoped Classical
noncomputable section
namespace FourSelmer.Twist
variable (W : WeierstrassCurve ℚ)

structure Good : Prop where
  full : Nat.card {x : W.toAffine.Point | (2:ℕ) • x=0} = 4
  cyclic : ¬ ∃ x : W.PointCoeff, addOrderOf x = 4 ∧ Stable W x

def family (d : ℤ) := model W (part d:ℚ)

theorem same_curve {x y : ℤ} (p : x ≠ 0) (q : y ≠ 0)
    (t : IsSquare ((x:ℚ)/y)) : family W x = family W y := by
  rw [family,family,(part_eq_iff p q).mpr t]

theorem signed (d : ℤ) (p : d ≠ 0) :
    ∃ (r : SeparableClosure ℚ) (f : W.PointCoeff ≃+ (family W d).PointCoeff),
      r^2=algebraMap ℚ _ (d:ℚ) ∧
      ∀ (σ : AbsoluteGaloisGroup ℚ) (P : W.PointCoeff),
      σ • f P = if σ r = r then f (σ • P) else -f (σ • P) := by
  unfold family
  obtain ⟨v,hv,j⟩ := rat_part p
  obtain ⟨u,hu⟩ := unit_root (Int.cast_ne_zero.mpr (part_ne d) : (part d:ℚ)≠0)
  let f := algebraMap ℚ (SeparableClosure ℚ)
  have t : f v ≠ 0 := (map_ne_zero _).mpr hv
  refine ⟨f v * (u:SeparableClosure ℚ),lift W hu,?_,?_⟩
  · rw [mul_pow,hu,j,map_mul,map_pow]
  · intro σ P
    have z : σ (f v) = f v := σ.commutes v
    refine (conjugate W hu σ P).trans ?_
    apply if_congr _ rfl rfl
    rw [map_mul,z,mul_right_inj' t]

variable [W.IsElliptic]

instance familyElliptic (d : ℤ) : (family W d).IsElliptic :=
  elliptic W (Int.cast_ne_zero.mpr (part_ne d))

theorem good_family (h : Good W) (d : ℤ) : Good (family W d) := by
  refine ⟨(split_iff _).mp ?_,(noLine_iff _).mp ?_⟩
  · exact (split_model W (Int.cast_ne_zero.mpr (part_ne d))).mpr ((split_iff W).mpr h.full)
  · exact (noLine_model W (Int.cast_ne_zero.mpr (part_ne d))).mpr ((noLine_iff W).mpr h.cyclic)

def members (d : ℤ) := Tower.asRow (family W d)
def paths (d : ℤ) := Tower.path (family W d)

theorem actual (h : Good W) {B : ℕ} {b : Change.Parity} {c : ℝ}
    (L : Sieve.Level B) (v : 0<c) (s : Change.Inputs B b (paths W) c) :
    Compare.Data (members W) (paths W) B b c := by
  apply Tower.actual_data (family W) L _ _ _ v s
  · intro d _
    exact elementary _ ((noLine_iff _).mpr (good_family W h d).cyclic)
  · intro d _
    exact (good_family W h d).full
  · intro u t d p
    rw [family,family,same t p]

#print axioms signed
#print axioms good_family
#print axioms actual
end FourSelmer.Twist

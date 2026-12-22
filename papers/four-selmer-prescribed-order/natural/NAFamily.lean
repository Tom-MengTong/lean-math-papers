import NXFamily
import NANatural
import NATransfer

/-! Attach a curve to the actual global character. Its sign is
computed by evaluating that character on the Galois automorphism. -/
open TauCeti WeierstrassCurve FourSelmer.Twist
open scoped Classical
noncomputable section
namespace FourSelmer.Character
variable (W : WeierstrassCurve ℚ)

abbrev curve (χ : X ℚ) := family W (equiv.symm χ).val

theorem twist (χ : X ℚ) :
    ∃ f : W.PointCoeff ≃+ (curve W χ).PointCoeff,
      ∀ (σ : AbsoluteGaloisGroup ℚ) (P : W.PointCoeff),
        σ • f P = if eval ℚ χ σ = 0 then f (σ • P) else -f (σ • P) := by
  have h := (equiv.symm χ).property.ne_zero
  obtain ⟨r,f,e,g⟩ := signed W _ h
  refine ⟨f,fun σ P => (g σ P).trans ?_⟩
  apply if_congr _ rfl rfl
  have t : ofInt ℚ h = χ := equiv.apply_symm_apply χ
  exact ((eval_root ℚ h e σ).symm.trans (by rw [t]))

theorem indexed_curve (d : ℤ) : curve W (indexed d) = family W d := by
  rw [curve,indexed,Equiv.symm_apply_apply,family,family,Twist.part_id (part_free d)]

variable [W.IsElliptic]

def profile (χ : X ℚ) : Walk.Path := Tower.path (curve W χ)

theorem integer_profile : profile W ∘ indexed = paths W := by
  funext d
  rw [Function.comp_apply,profile,paths]
  have g {A D : WeierstrassCurve ℚ} [A.IsElliptic] [D.IsElliptic] (e : A=D) :
      Tower.path A = Tower.path D := by subst D;rfl
  exact g (indexed_curve W d)

#print axioms twist
#print axioms integer_profile
end FourSelmer.Character

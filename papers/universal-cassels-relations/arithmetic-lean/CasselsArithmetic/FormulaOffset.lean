module

public import CasselsArithmetic.FormulaValues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Formula
open Delta FourLift
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
  {x y : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)}
local notation "G" => AbsoluteGaloisGroup K
local notation "V" => X.TorsionCoeff 2
local notation "M" => X.TorsionCoeff 4
local notation "Z" => Z1 G V
local notation "U" => UnitsCoeff K
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

omit [CharZero K] [X.IsElliptic] in
theorem residue_cont (p : Lift x) (f : Raised x) : Continuous (residual p f) := by
  have e : residual p f = Function.invFun (up X) ∘ (fun g => f.f g - p.a.val g) :=
    funext fun g => (Function.leftInverse_invFun (inj X) (residual p f g)).symm
  rw [e]
  exact continuous_of_discreteTopology.comp (f.cont.sub (mem_Z1_iff.mp p.a.property).1)

omit [CharZero K] [X.IsElliptic] in
theorem residue_boundary (p : Lift x) (f : Raised x) (g h : G) :
    g • residual p f h - residual p f (g*h) + residual p f g = boundary f g h := by
  apply inj X
  have sm (t : V) : up X (g • t) = g • up X t := rfl
  rw [map_add,map_sub,sm,residual_eq,residual_eq,residual_eq,
    (mem_Z1_iff.mp p.a.property).2,smul_sub]
  change _ = g • f.f h - f.f (g*h) + f.f g
  abel

theorem equiv (σ : G) (u v : V) : σ • weil u v = weil (σ • u) (σ • v) := by
  unfold weil
  rw [torsionCoeffWeilPairing_smul,map_smul]

theorem right_add (x y z : V) : weil x (y+z) = weil x y + weil x z := by
  rw [weil,weil,weil,map_add,map_add]

/-- Compare any cochain allowing zero correction to a cocycle lifting
the same representative. The difference paired with the second input
gives an honest global two-cocycle. -/
theorem offset (p : Lift x) (f : Raised x) (y : Z)
    (e : corrects f y 0 (FourLift.identity X)) :
    ∃ z : Z2 G U, ∀ g h, z.val (g,h) = weil (residual p f g) (g • y.val h) := by
  refine ⟨⟨fun u => weil (residual p f u.1) (u.1 • y.val u.2),mem_Z2_iff.mpr
    ⟨?_,fun g h k => ?_⟩⟩,fun _ _ => rfl⟩
  · exact (continuous_of_discreteTopology (f:=fun w : V × V => weil w.1 w.2)).comp
      (((residue_cont p f).comp continuous_fst).prodMk
        (continuous_fst.smul ((mem_Z1_iff.mp y.property).1.comp continuous_snd)))
  · have j : 0 = weil (boundary f g h) ((g*h) • y.val k) := by
      have r := e.2 g h k
      rw [← map_smul,Mark.weil_eq] at r
      simpa only [Pi.zero_apply,smul_zero,sub_zero,add_zero] using r
    rw [← residue_boundary p f,weil_add,weil_sub] at j
    dsimp only
    rw [equiv,← mul_smul,(mem_Z1_iff.mp y.property).2,smul_add,← mul_smul,right_add]
    -- Reassociate in the additive group of units.
    have u := eq_neg_of_add_eq_zero_left j.symm
    have w := eq_add_of_sub_eq u
    rw [w]
    abel

end Formula
end
end CasselsRelations.Arith

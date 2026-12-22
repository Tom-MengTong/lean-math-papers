import NCScalar
import NBCycles

/-! The continuous connecting map on a cyclic subgroup, in the
cohomology library used to define the actual Selmer groups. -/
open TauCeti TauCeti.ContCohomology WeierstrassCurve
open FourSelmer.Twist FourSelmer.Favored FourSelmer.Tower
noncomputable section
namespace FourSelmer.Boundary
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

def sequence : DiscreteShortExact (AbsoluteGaloisGroup ℚ)
    (W.TorsionCoeff 2) (W.TorsionCoeff 4) (W.TorsionCoeff 2) where
  incl := liftCoeff W 2
  proj := lowerCoeff W 2
  incl_equivariant _ _ := rfl
  proj_equivariant σ y := Subtype.ext (smul_comm (2:ℕ) σ y.val)
  incl_injective := fun _ _ e => Subtype.ext (congrArg (fun P : W.TorsionCoeff 4 => P.val) e)
  proj_surjective y := by
    obtain ⟨x,t⟩ := (W.kummerShortExact 2 (unit ℚ 2)).proj_surjective y.val
    change (2:ℕ) • x = y.val at t
    have k : (4:ℕ) • x = 0 := by
      rw [show (4:ℕ)=2*2 by rfl,mul_smul,t]
      exact two_iff.mp y.property
    exact ⟨⟨x,AddSubgroup.torsionBy.nsmul_iff.mpr k⟩,Subtype.ext t⟩
  exact y := by
    constructor
    · intro e
      have p : (2:ℕ) • y.val = 0 := congrArg Subtype.val e
      exact ⟨⟨y.val,two_iff.mpr p⟩,rfl⟩
    rintro ⟨x,rfl⟩
    exact Subtype.ext (two_iff.mp x.property)

variable (h : Good W) (J : Subgroup (AbsoluteGaloisGroup ℚ))

def invariant (y : W.TorsionCoeff 2) : H0 J (W.TorsionCoeff 2) :=
  ⟨y,fun σ => trivial W h σ.val y⟩

def connecting (y : W.TorsionCoeff 2) :=
  ((sequence W).restrict J).explicitDelta0 (invariant W h J y)

theorem represents (y : W.TorsionCoeff 2) :
    ∃ z : Z1 J (W.TorsionCoeff 2),
      connecting W h J y = H1pi _ _ z ∧ ∀ σ : J, z.val σ = D W h σ.val y := by
  let S := (sequence W).restrict J
  obtain ⟨x,e⟩ := S.proj_surjective y
  have g (σ : J) : S.incl (D W h σ.val y) = σ • x - x := by
    apply Subtype.ext
    exact lift_eval (points W h) σ.val (x:=x.val) (y:=y) (congrArg Subtype.val e)
  exact ⟨_, S.explicitDelta0_apply (invariant W h J y) e
    (a:=fun σ => D W h σ.val y) g,fun _ => rfl⟩

#print axioms represents
end FourSelmer.Boundary

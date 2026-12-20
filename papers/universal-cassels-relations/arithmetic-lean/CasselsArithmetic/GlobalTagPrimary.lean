module

public import CasselsArithmetic.GlobalTagScalar

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open Mixed ResiduePair
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "X" => Xcurve r D
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "Z" => Z1 G U
local notation "T₀" => T r D
local notation "P₀" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "base" => H1 G U
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000


/-- A squareclass on the primary coordinate, before dividing by 5. -/
def Primary (x : base) (a : ℤ) : Prop :=
  ∃ u : ℚˣ, (u:ℚ) = a ∧ tests (markedTest r D) x = value u

/-- A global representative lying on the rational line. -/
def Secondary (x : base) (a : ℤ) : Prop :=
  ∃ ξ : Z, H1pi _ _ ξ = x ∧ ∀ σ : G,
    (ξ.val σ = 0 ∨ ξ.val σ = T₀) ∧ Mixed.Reads σ (a:Closure) (if ξ.val σ = 0 then 0 else 1)

variable {a : ℤ} {x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    {ξ : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}

theorem Primary.tag (k : Primary x a) (e : H1pi _ _ ξ = x) (σ : G) :
    Mixed.Reads σ (a:Closure) (x₂ (ξ.val σ)) := by
  obtain ⟨u,p,l⟩ := k
  have m := cohom_read (markedTest r D) ((congrArg (tests (markedTest r D)) e).trans l) σ
  have t : val₂ ℚ (markedTest r D (ξ.val σ)) = x₂ (ξ.val σ) := by
    apply two_ext (by rw [Nat.card_eq_fintype_card,ZMod.card])
    rw [val₂_zero,markedTest,test_kernel,test_ker]
  rw [p,Rat.cast_intCast,t] at m
  exact m

theorem Secondary.tag (k : Secondary x a) (e : H1pi _ _ ξ = x) (σ : G)
    (q : σ g = g) :
    x₂ (ξ.val σ) = 0 ∧ Mixed.Reads σ (a:Closure) (x₁ (ξ.val σ)) := by
  obtain ⟨y,p,l⟩ := k
  rw [same (e.trans p.symm) (fixed_actions h hg σ q)]
  refine ⟨(test_ker _ _).mpr (l σ).1,?_⟩
  have t : x₁ (y.val σ) = if y.val σ = 0 then 0 else 1 := by
    rcases (l σ).1 with b|b
    · simp [b]
    rw [b,test_ne (Pnz h hg) (Tnz r D) (axes h hg).symm,ite_eq_right (Tnz r D)]
  rw [t]
  exact (l σ).2

theorem Secondary.zero (k : Secondary x a) : tests (markedTest r D) x = 0 := by
  obtain ⟨y,rfl,l⟩ := k
  rw [tests,QuotientAddGroup.mk'_apply,explicitCoeff1_mk,H1pi_eq_zero_iff,mem_B1_iff]
  refine ⟨0,fun σ => ?_⟩
  erw [cocyclesMap1_apply]
  exact (sub_eq_zero.mpr (smul_zero σ)).trans ((test_kernel _ _ _).mpr (l σ).1).symm

end GlobalTag
end
end CasselsRelations.Arith

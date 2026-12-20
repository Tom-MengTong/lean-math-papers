module

public import CasselsArithmetic.AtlasKernel
public import CasselsArithmetic.BalanceBasis

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Statement
open Primes CasselsRelations.Frame Blocks42 Atlas Module LinearMap
variable {I P : Type} [Fintype I] [Fintype P] {o : Old P}
    {b : I → Row} {D : ℕ} {g : Closure} {τ : Places}
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 60000

variable (t : Data o b D g τ)
local notation "U" => I → F

/-- The pure two-Selmer quotient, with its elementary abelian group
viewed as a vector space over F₂. -/
def V := Pure t

instance group : AddCommGroup (V t) := inferInstanceAs (AddCommGroup (Pure t))

omit [Fintype I] in
theorem killed (x : Pure t) : (2:ℕ) • x = 0 := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  obtain ⟨y,rfl⟩ := Atlas.onto t x
  rw [two_smul,← map_add,selmer_two (V:=Xcurve (b t.ref) D) (τ:=τ) (m:=2) rfl y,map_zero]

instance scalars : Module F (V t) := AddCommGroup.zmodModule (killed t)

/-- Read the vector space as the original quotient. -/
def forget : V t ≃+ Pure t := AddEquiv.refl _

/-- Any additive identification with the elementary abelian quotient is linear. -/
def linearize {m : ℕ} (e : Vec m ≃+ Pure t) : Vec m ≃ₗ[F] V t :=
  let a := e.trans (forget t).symm
  LinearEquiv.ofBijective (a.toAddMonoidHom.toZModLinearMap 2) a.bijective

end Statement
end
end CasselsRelations.Arith

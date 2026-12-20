module

public import CasselsArithmetic.MainResultQuotients

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MainResult
open Module LinearMap
variable {U : Type} [AddCommGroup U] [Module F U] (K : Flag U) {n r : ℕ}
set_option maxHeartbeats 225000
set_option synthInstance.maxHeartbeats 40000

/-- Data prescribed on the successive subquotients in Proposition 4.2. -/
structure Choices (n r : ℕ) where
  C : (U ⧸ K.J) →ₗ[F] Alt n
  Ψ : (K.J ⧸ K.J₀.comap K.J.subtype) →ₗ[F] Mix n r
  E : (K.J₀ ⧸ K.J₁.comap K.J₀.subtype) →ₗ[F] Alt r

variable {K} (p : Choices K n r)

/-- Evaluation on representatives. -/
def Choices.left (u : U) : Alt n := via K.J p.C u

def Choices.cross (u : K.J) : Mix n r := via (K.J₀.comap K.J.subtype) p.Ψ u

def Choices.right (u : K.J₀) : Alt r := via (K.J₁.comap K.J₀.subtype) p.E u

theorem Choices.extend :
    ∃ (X : U →ₗ[F] Upper n) (Y : U →ₗ[F] Rectangle n r) (Z : U →ₗ[F] Upper r),
      K.J ≤ ker X ∧ K.J₀ ≤ ker Y ∧ K.J₁ ≤ ker Z ∧
      (∀ u, X u = entry n (p.left u)) ∧
      (∀ u : K.J, Y u.val = rectangle n r (p.cross u)) ∧
      (∀ u : K.J₀, Z u.val = entry r (p.right u)) := by
  obtain ⟨Y,pY,fY⟩ := via_extend K.J₀ K.J K.first ((rectangle n r).comp p.Ψ)
  obtain ⟨Z,pZ,fZ⟩ := via_extend K.J₁ K.J₀ K.second ((entry r).comp p.E)
  let X := (entry n).comp (via K.J p.C)
  have pX : K.J ≤ ker X := by
    intro u hu
    rw [mem_ker]
    exact (congrArg (entry n) (mem_ker.mp (via_kills K.J p.C hu))).trans (map_zero _)
  exact ⟨X,Y,Z,pX,pY,pZ,fun _ => rfl,fY,fZ⟩

/-- The first quotient alone, for full form realization. -/
def leftOnly (K : Flag U) (C : (U ⧸ K.J) →ₗ[F] Alt n) : Choices K n 0 := ⟨C,0,0⟩

end MainResult
end
end CasselsRelations.Arith

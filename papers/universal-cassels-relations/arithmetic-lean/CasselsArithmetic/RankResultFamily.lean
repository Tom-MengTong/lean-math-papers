module

public import CasselsArithmetic.RankResultEstimate
public import CasselsArithmetic.DomainFilters
public import CasselsArithmetic.StatementDegree

@[expose] public section
namespace CasselsRelations.Arith
noncomputable section
namespace RankResult
open Module LinearMap Classical
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement Domain

variable {u : I → F}

/-- The intrinsic upper bound on the middle stratum. -/
theorem upper (e : u ∈ (F₀).J) :
    finrank F (range (Φ t u)) ≤ 2 * finrank F (V t ⧸ K t) :=
  bound _ (K t) (fun _ _ => Atlas.phi_symm t u _ _) (vanishKK t e)

/-- The rank formula in any coordinates whose first factor is the
signed subspace. No choice of splitting is required for the bound. -/
theorem split_formula {K' H' : Type} [AddCommGroup K'] [AddCommGroup H']
    [Module F K'] [Module F H'] [FiniteDimensional F K'] [FiniteDimensional F H']
    (f : (K' × H') ≃ₗ[F] V t) (e : u ∈ (F₀).J)
    (i : ∀ x, f (x,0) ∈ K t) :
    finrank F (range (Φ t u)) = 2 * finrank F (range (mixed f (Φ t u))) +
      finrank F (range (restricted (mixed f (Φ t u)) (bottom f (Φ t u)))) := by
  apply formula _ _ _ (fun _ _ => Atlas.phi_symm t u _ _)
  exact split _ _ (fun x y => vanishKK t e _ (i x) _ (i y))

end RankResult
end
end CasselsRelations.Arith

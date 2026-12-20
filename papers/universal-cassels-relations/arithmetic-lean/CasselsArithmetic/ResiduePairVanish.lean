module

public import CasselsArithmetic.DeltaCancel

public import CasselsArithmetic.ResiduePairLine

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

variable {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic]
local notation "M" => X.TorsionCoeff 2
local notation "Z" => Z1 G M
local notation "P" => X.torsionWeilBrauerPairing 2 (two_unit R)
local notation "L" => X.localTateWeilPairing 2 (two_unit R)

open Mixed
variable {s t : AbsoluteGaloisGroup ℚ_[p]}
local notation "W" => X.torsionCoeffWeilPairing 2 (two_unit R)

theorem cup_eq (a : Split X) (x y z : Z)
    (k : ∀ σ τ, W (x.val σ) (y.val τ) = W (x.val σ) (z.val τ)) :
    P (H1pi _ _ x) (H1pi _ _ y) = P (H1pi _ _ x) (H1pi _ _ z) := by
  obtain ⟨b,q,u⟩ := Delta.cup x y
  obtain ⟨c,r,v⟩ := Delta.cup x z
  rw [← q,← r]
  congr 2
  apply Subtype.ext
  funext ⟨σ,τ⟩
  rw [u,v,a σ (y.val τ),a σ (z.val τ)]
  unfold Delta.weil
  rw [k]

theorem vanish (a : Split X) (o : Isotropic X)
    (k : Tame (p := p) s) (l : Generator (p := p) t)
    (x y : Z) (e : ∀ σ ∈ inert R, x.val σ = 0)
    (q : bit X (x.val t) (y.val s) = 0) :
    P (H1pi _ _ x) (H1pi _ _ y) = 0 := by
  by_cases f : x.val t = 0
  · rw [l.zero x e f]
    change P 0 _ = 0
    simp
  obtain ⟨u,j⟩ := other f
  let z := retract a u (proj a (x.val t) y)
  have r : ∀ σ ∈ inert R, z.val σ = 0 := by
    have v := k.2 (proj a (x.val t) y) ((val₂_zero _).mp q)
    intro σ h
    change onto u ((proj a (x.val t) y).val σ) = 0
    rw [v σ h,map_zero]
  have w : ∀ σ τ, W (x.val σ) (y.val τ) = W (x.val σ) (z.val τ) := by
    intro σ τ
    rcases l.line a x e f σ with h|h
    · rw [h,map_zero];rfl
    rw [h]
    exact (project a j y τ).symm
  rw [cup_eq a x y z w]
  exact o _ ⟨⟨x,e⟩,rfl⟩ _ ⟨⟨z,r⟩,rfl⟩

end ResiduePair
end
end CasselsRelations.Arith

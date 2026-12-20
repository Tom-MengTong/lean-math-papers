module

public import CasselsArithmetic.GlobalTagTame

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


variable {J : Type} [Fintype J] {q l : J → ℕ} (t : SplitData D q l)
    {a : J → F}
    {x : H1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    {ξ : Z1 (AbsoluteGaloisGroup ℚ) ((Xcurve r D).TorsionCoeff 2)}
    (e : H1pi _ _ ξ = x)
local notation "S" => Primes.scalar q (dot (eps ∘ q) a) 0 a
local notation "R" => Primes.scalar q 0 0 a

variable {p : ℕ} [pp : Fact p.Prime]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s f : AbsoluteGaloisGroup ℚ_[p]} (k : Tame (p := p) s) (odd : 2 < p)
    (n : ¬ p ∣ 5) (m : Generator (p := p) f)
local notation "σ" => absoluteGaloisGroupMap τ s
local notation "ρ" => absoluteGaloisGroupMap τ f

include t e odd
include k in
theorem Primary.tame (u : Primary x R) (i : J) (p₀ : p = q i) :
    x₂ (ξ.val σ) = a i :=
  (u.tag e σ).unique (at_split t a τ k odd i p₀ 0) (nonzero t a _)

include k n in
theorem Secondary.tame (u : Secondary x S) (i : J) (p₀ : p = q i) :
    x₂ (ξ.val σ) = 0 ∧ x₁ (ξ.val σ) = a i := by
  obtain ⟨v,j⟩ := u.tag h hg e σ (on_inertia τ k odd hg n)
  exact ⟨v,j.unique (at_split t a τ k odd i p₀ _) (nonzero t a _)⟩

include h hg k n in
theorem Secondary.inert (u : Secondary x S) (d : ∀ i, p ≠ q i) :
    ξ.val σ = 0 := by
  obtain ⟨v,j⟩ := u.tag h hg e σ (on_inertia τ k odd hg n)
  exact LocalEight.separate h hg (j.unique (at_inert t a τ k odd d _) (nonzero t a _)) v

include m in
theorem Primary.old (u : Primary x R) (d : ∀ i, p ≠ q i) :
    x₂ (ξ.val ρ) = dot (nb p ∘ q) a :=
  (u.tag e ρ).unique (old_pos t a τ m odd d) (nonzero t a _)

include m in
theorem Secondary.old (u : Secondary x S) (sq : IsSquare (5:ℚ_[p])) (d : ∀ i, p ≠ q i) :
    x₂ (ξ.val ρ) = 0 ∧ x₁ (ξ.val ρ) = dot (fun i => nb (q i) p) a := by
  obtain ⟨v,j⟩ := u.tag h hg e ρ (LocalEight.fixed hg τ sq f)
  exact ⟨v,j.unique (old_signed t a τ m odd d) (nonzero t a _)⟩

end GlobalTag
end
end CasselsRelations.Arith

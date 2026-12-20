module

public import CasselsArithmetic.DeltaFamily
public import CasselsArithmetic.DeltaGood
public import CasselsArithmetic.CofiniteKummer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Delta
open Primes CasselsRelations.Frame
variable {r s t : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic] [(Xcurve t D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {q : Site n I → ℕ}
  (h : Good r D) (k : Good s D) (l : Good t D) (hg : g^2 = 5)
  (al : Aligned o L q D) (cr : Certified r o.d) (cs : Certified s o.d) (ct : Certified t o.d)
  (wr : covered o r) (ws : covered o s) (wt : covered o t) (τ : Places)
local notation "X" => Xcurve r D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

open Filter ValuativeRel

theorem finite_profile {x y : S} {c : MS.LocalBr} (e : Profile h k l hg τ x y c) :
    Function.HasFiniteSupport (fun p : Nat.Primes => MS.finiteInv c p) := by
  have ev : ∀ᶠ p : Nat.Primes in cofinite, c (.finite p.val p.property) = 0 := by
    filter_upwards [cofinite_good X,cofinite_good (Xcurve s D),cofinite_good (Xcurve t D),
      eventually_prime_away 2 (by decide)] with p u v w d
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have nd : ¬ p.val ∣ 2 := by exact_mod_cast d
    obtain ⟨i,i'⟩ := u
    obtain ⟨j,j'⟩ := v
    obtain ⟨b,b'⟩ := w
    obtain ⟨z,hz⟩ := rep_exists τ x (finitePlace p.val)
    obtain ⟨a,ha⟩ := rep_exists τ y (finitePlace p.val)
    have aw := local_mem τ y (finitePlace p.val)
    rw [← show H1pi _ _ a = _ from ha] at aw
    exact good_zero (A := X) (B := (Xcurve s D)⁄ℚ_[p.val]) (D := (Xcurve t D)⁄ℚ_[p.val])
      nd (e _ _ _ hz ha) aw
  apply (eventually_cofinite.mp ev).subset
  intro p hp he
  apply hp
  let _ : Fact p.val.Prime := ⟨p.property⟩
  change c (finitePlace p.val) = 0 at he
  change invMap ℚ_[p.val] (c (finitePlace p.val)) = 0
  rw [he]
  exact map_zero (invMap ℚ_[p.val])

include al cr cs ct wr ws wt in
/-- Existence, uniqueness and finite support of the actual relative
local values. No global evaluation or correction cochain is assumed. -/
theorem supported (x y : S) : ∃! c, Profile h k l hg τ x y c ∧
    Function.HasFiniteSupport (MS.finiteInv c) ∧ ∀ v, (2:ℕ) • c v = 0 := by
  obtain ⟨c,i,u⟩ := profile_unique h k l hg al cr cs ct wr ws wt τ x y
  refine ⟨c,⟨i,finite_profile h k l hg τ i,fun v => ?_⟩,fun c' j => u c' j.1⟩
  obtain ⟨a,ha⟩ := rep_exists τ x v
  obtain ⟨b,hb⟩ := rep_exists τ y v
  exact (i v a b ha hb).two

end Delta
end
end CasselsRelations.Arith

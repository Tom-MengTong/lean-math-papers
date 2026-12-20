module

public import CasselsArithmetic.GlobalTagProduct
public import CasselsArithmetic.GlobalTagCurve
public import CasselsArithmetic.GlobalTagBase

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace GlobalTag
open Primes CasselsRelations.Frame
open ResiduePair hiding scalar
variable {J : Type} [Fintype J] {D : ℕ} {q g : J → ℕ}
    (t : SplitData D q g) (x : J → F)
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "sgnRep" => scalar q (dot (eps ∘ q) x) 0 x
local notation "pos" => scalar q 0 0 x
set_option maxHeartbeats 800000


variable {p : ℕ} [hp : Fact p.Prime]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s : AbsoluteGaloisGroup ℚ_[p]} (k : Tame (p := p) s) (odd : 2 < p)
local notation "σ" => absoluteGaloisGroupMap τ s

include k odd in
theorem prime_tame {a : ℕ} (r : a.Prime) :
    Mixed.Reads σ a (if p = a then 1 else 0) := by
  obtain ⟨u,d⟩ := IsAlgClosed.exists_pow_nat_eq (a:Closure) (by decide : 0 < 2)
  refine ⟨u,d,?_⟩
  split
  · next e => simp [ResiduePair.twist_sign τ d odd r.squarefree (dvd_of_eq e) k]
  · next e => simp [ResiduePair.quiet τ d odd ((Nat.coprime_primes hp.out r).mpr e) k.1]

include t k odd

theorem at_split (i : J) (e : p = q i) (a : F) :
    Mixed.Reads σ (scalar q a 0 x:Closure) (x i) := by
  have u := signed_product x (a := a) (fun j => prime_tame τ k odd (t.pr j))
    (UpperEntry.quiet_neg τ odd k.1)
  simpa [dot,e,t.inj.eq_iff] using u

theorem at_inert (e : ∀ i, p ≠ q i) (a : F) :
    Mixed.Reads σ (scalar q a 0 x:Closure) 0 := by
  have u := signed_product x (a := a) (fun j => prime_tame τ k odd (t.pr j))
    (UpperEntry.quiet_neg τ odd k.1)
  simpa [dot,e] using u

omit t in
theorem on_inertia {g : Closure} (hg : g^2 = 5) (n : ¬p ∣ 5) : σ g = g := by
  exact ResiduePair.quiet τ (a := 5) (by simpa using hg) odd
    (hp.out.coprime_iff_not_dvd.mpr n) k.1

end GlobalTag
end
end CasselsRelations.Arith

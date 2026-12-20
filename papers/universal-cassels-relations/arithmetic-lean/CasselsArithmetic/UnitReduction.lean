module

public import CasselsArithmetic.DyadicClasses
public import CasselsArithmetic.UnitTests
public import CasselsArithmetic.ReadCover

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]
local notation "R" => ℚ_[p]

theorem valuation_step {x : R} (hx : x ≠ 0) :
    EvenVal x ∨ EvenVal (x * (p:R)) := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let m := x.valuation
  have k : ∀ j : ℤ, ‖(p:R)^j‖^2 = (p:ℝ)^(-(j+j)) := by
    intro j
    rw [norm_zpow,Padic.norm_p,sq,← zpow_add₀ (inv_ne_zero hp), inv_zpow, zpow_neg]
  by_cases e : m % 2 = 0
  · left
    exact ⟨(p:R)^(m/2),by rw [k,Padic.norm_eq_zpow_neg_valuation hx,
      show m/2 + m/2 = x.valuation by unfold m at *; omega]⟩
  right
  refine ⟨(p:R)^((m+1)/2),?_⟩
  rw [k,norm_mul,Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_p,← zpow_neg_one,
    ← zpow_add₀ hp,show -x.valuation + -1 = -((m+1)/2+(m+1)/2) by unfold m at *; omega]

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic]

theorem source_unit_hit (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f)
    (v : covered o r) (hp : 2 < p) (np : p ≠ 5) (out : ∀ i, p ≠ f i)
    {x : R} (hx : x ≠ 0) (e : EvenVal x) : hit (coeffA r D) (coeffB r D) x := by
  obtain ⟨u,t,i,k⟩ := e.normal hx
  apply (cover_hits h c s v hp np out i).1.square_mul_iff hx
  exact ⟨u*t,by rw [k]; ring⟩

theorem signed_prime (hp : 2 < p) :
    ∃ z : ℤ, z.natAbs = p ∧ (z : ZMod 4) = 1 := by
  have pr := (Fact.out : p.Prime).odd_of_ne_two hp.ne'
  have e : p % 4 = 1 ∨ p % 4 = 3 := by have := Nat.odd_iff.mp pr; omega
  rcases e with e|e
  · refine ⟨p,rfl,?_⟩
    rw [Int.cast_natCast,← ZMod.natCast_mod p 4,e,Nat.cast_one]
  · refine ⟨-(p:ℤ),by simp,?_⟩
    rw [Int.cast_neg,Int.cast_natCast,← ZMod.natCast_mod p 4,e]
    decide

theorem signed_step (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f)
    (v : covered o r) (hp : 2 < p) (np : p ≠ 5) (out : ∀ i, p ≠ f i)
    {x : R} (hx : x ≠ 0) :
    ∃ z : ℤ, (z.natAbs = 1 ∨ z.natAbs = p) ∧ (z : ZMod 4) = 1 ∧
      hit (coeffA r D) (coeffB r D) (x*z) := by
  rcases valuation_step hx with m|m
  · exact ⟨1,.inl rfl,by simp,by simpa using source_unit_hit h c s v hp np out hx m⟩
  obtain ⟨z,k,l⟩ := signed_prime hp
  have nz : z ≠ 0 := Int.natAbs_ne_zero.mp (k ▸ (Fact.out : p.Prime).ne_zero)
  refine ⟨z,.inr k,l,source_unit_hit h c s v hp np out
    (mul_ne_zero hx (by exact_mod_cast nz)) (m.congr ?_)⟩
  rw [norm_mul,norm_mul,← congrArg (fun m : ℕ => (m:R)) k]
  cases z <;> simp [add_comm]
  left; rw [← norm_neg (-_ + -_)];simp [add_comm]

end
end CasselsRelations.Arith

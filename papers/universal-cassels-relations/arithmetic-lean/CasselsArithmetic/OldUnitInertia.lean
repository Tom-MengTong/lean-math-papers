module

public import CasselsArithmetic.OldUnitValuation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace OldUnit
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "C" => SeparableClosure ℚ_[p]
local notation "V" => valuation (SeparableClosure ℚ_[p])
local notation "ι" => algebraMap ℚ_[p] (SeparableClosure ℚ_[p])
local notation "G" => AbsoluteGaloisGroup ℚ_[p]

theorem integral_val {x : C} (h : V x = 1) : _root_.IsIntegral 𝒪[K] x :=
  (Valuation.Integers.isIntegral_iff_valuation_le_one
    (Valuation.integer.integers (valuation K)) x).mpr h.le

theorem fixes {s : G} (k : s ∈ inert ℚ_[p]) {x : C}
    (h : V x = 1) (a : V (s x - x) = 1) : s x = x := by
  obtain ⟨σ,m,rfl⟩ := k
  change Gal(AlgebraicClosure K/K) at σ
  change V (absoluteGaloisGroupRestrictEquiv K σ x - x) = 1 at a
  let i := (separableClosure K (AlgebraicClosure K)).val.restrictScalars 𝒪[K]
  have e : i (absoluteGaloisGroupRestrictEquiv K σ x) = σ (i x) :=
    coe_absoluteGaloisGroupRestrictEquiv_apply K σ x
  have inv := integral_val (x := (absoluteGaloisGroupRestrictEquiv K σ x - x)⁻¹)
    (by rw [map_inv₀,a,inv_one])
  have b := (isIntegral_algHom_iff i i.injective).mpr inv
  rw [map_inv₀,map_sub,e] at b
  apply i.injective
  exact e.trans (inertia_separates m _ ((isIntegral_algHom_iff i i.injective).mpr
    (integral_val h)) b)

theorem radical {s : G} (o : 2 < p) (k : s ∈ inert ℚ_[p]) {x : C}
    (h : V x = 1) (a : s (x^2) = x^2) : s x = x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow s x 2).symm.trans a) with e|e
  · exact e
  apply fixes k h
  rw [e,show -x - x = -(2*x) by ring,Valuation.map_neg,map_mul,val_two o,h,one_mul]

variable {s : AbsoluteGaloisGroup ℚ_[p]} (o : 2 < p) (k : ResiduePair.Tame (p := p) s)
include o k in
theorem read {d : K} (n : d ≠ 0) {z : C} (f : s (z^2) = z^2)
    (y : V (z^2) = V (ι d)) :
    s z = z ↔ (2:ℤ) ∣ d.valuation := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (ι d) (by decide : 0 < 2)
  have ne := (map_ne_zero ι).mpr n
  have i : V (ι d) ≠ 0 := (map_ne_zero V).mpr ne
  have j : V (z/u) = 1 := by
    have v := val_unique (x := z/u) (y := 1) (by rw [← map_pow,div_pow,h,map_div₀,y,div_self i,map_one,one_pow])
    simpa only [map_one] using v
  have a : s (z/u) = z/u := radical o k.1 j (by rw [div_pow,h,map_div₀,f,s.commutes])
  rw [map_div₀] at a
  have nu : u ≠ 0 := by intro b;apply ne; rw [← h,b];simp
  have nz : z ≠ 0 := by intro b;apply i;rw [← y,b,zero_pow (by decide),map_zero]
  rw [← ResiduePair.root_valuation k o n h]
  rw [div_eq_div_iff ((map_ne_zero s).mpr nu) nu] at a
  exact ⟨fun e => mul_left_cancel₀ nz (by rw [e] at a;exact a.symm),
    fun e => mul_right_cancel₀ nu (by rw [e] at a;exact a)⟩

end OldUnit
end
end CasselsRelations.Arith

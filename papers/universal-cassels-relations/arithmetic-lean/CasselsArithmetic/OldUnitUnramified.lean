module

public import CasselsArithmetic.OldUnitCollision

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
variable {X : WeierstrassCurve ℚ_[p]}
open Mixed Delta
open ResiduePair
variable [X.IsElliptic] {T : X.TorsionCoeff 2} {s t : AbsoluteGaloisGroup ℚ_[p]} {d : ℚ_[p]}
local notation "M" => X.TorsionCoeff 2

theorem even_iff {x : K} (n : x ≠ 0) : EvenVal x ↔ (2:ℤ) ∣ x.valuation := by
  constructor
  · rintro ⟨y,h⟩
    have m : y ≠ 0 := by
      intro i
      rw [i,norm_zero,zero_pow (by decide)] at h
      exact n (norm_eq_zero.mp h)
    have a := Trace.unit_val (z := x/(y*y))
      (by rw [norm_div,norm_mul,h,sq,div_self (mul_ne_zero (norm_ne_zero_iff.mpr m)
        (norm_ne_zero_iff.mpr m))])
    have b := Padic.valuation_mul (div_ne_zero n (mul_ne_zero m m)) (mul_ne_zero m m)
    rw [div_mul_cancel₀ _ (mul_ne_zero m m),a,zero_add,Padic.valuation_mul m m] at b
    exact ⟨_,b.trans (two_mul _).symm⟩
  rintro ⟨k,e⟩
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  exact ⟨(p:K)^k,by rw [Padic.norm_eq_zpow_neg_valuation n,e,two_mul,norm_zpow,
    Padic.norm_p,sq,← zpow_add₀ (inv_ne_zero hp), inv_zpow, zpow_neg]⟩

theorem scalar_iff (o : 2 < p) (x : Z1 G (KummerCoeff K 2)) :
    UnitClass (x : H1 G (KummerCoeff K 2)) ↔ ∀ g ∈ inert K, x.val g = 0 := by
  obtain ⟨v,h⟩ := scalar x
  change UnitClass (H1pi _ _ x) ↔ _
  rw [h,unit_value,even_iff (une v),inertia_iff o h]

omit [X.IsElliptic] in
theorem projected (o : 2 < p) (z : Z1 G M)
    (f : M →+[G] KummerCoeff K 2) :
    UnitClass (tests (W := X) f (H1pi _ _ z)) ↔ ∀ g ∈ inert K, f (z.val g) = 0 := by
  change UnitClass (tests (W := X) f (z : H1 G M)) ↔ _
  rw [tests,explicitCoeff1_mk,scalar_iff o]
  refine forall_congr' fun g => ?_
  erw [cocyclesMap1_apply]
  rfl

omit [X.IsElliptic] in
theorem onto_line (a : Split X) (o : 2 < p) (j : Generator (p := p) t) (w : M) :
    ∃ x : Z1 G M, (∀ g ∈ inert K, x.val g = 0) ∧ x.val t = w := by
  obtain ⟨b,l,m⟩ := nonsquare_integer o
  let z := Units.mk0 (b:K) (norm_pos_iff.mp (l.symm ▸ zero_lt_one))
  obtain ⟨c,u⟩ := rep z
  have h := (inertia_iff o u).mpr (by rw [Trace.unit_val (z := (z:K)) l];simp)
  have f : c.val t ≠ 0 := by rw [Ne,j.trivial c h,u,value_zero_iff];exact m
  refine ⟨retract a w c,?_,?_⟩
  · intro g k
    change onto w (c.val g) = 0
    rw [h g k,map_zero]
  change (if val₂ K (c.val t) = 0 then 0 else w) = w
  rw [ite_eq_right (mt (val₂_zero _).mp f)]

end OldUnit
end
end CasselsRelations.Arith

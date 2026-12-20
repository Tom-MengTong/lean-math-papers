module

public import CasselsArithmetic.ResiduePairTame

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

variable {s t : AbsoluteGaloisGroup ℚ_[p]}

theorem scalar_root {v : Rˣ} {z : SeparableClosure R}
    (n : z^2 = algebraMap R (SeparableClosure R) (v:R)) {x : C} (e : H1pi _ _ x = value v)
    (g : G) : x.val g = 0 ↔ g z = z := by
  have m : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at n
    exact une v ((map_eq_zero_iff _ (algebraMap R (SeparableClosure R)).injective).mp n.symm)
  let y := Units.mk0 z m
  have f : y^2 = Units.map (algebraMap R (SeparableClosure R)).toMonoidHom v :=
    Units.ext (by rw [Units.val_pow_eq_pow_val];exact n)
  let w : C := ⟨TauCeti.kummerCocycle f, TauCeti.kummerCocycle_mem_Z1 f⟩
  have eq : x = w := by
    apply inj
    rw [e,value,kummerMap_eq_kummerCocycleClass _ f,kummerCocycleClass_def]
  rw [eq]
  change TauCeti.kummerCocycle f g = 0 ↔ _
  rw [TauCeti.kummerCocycle_eq_zero_iff,Units.ext_iff,AlgEquiv.smul_units_def,Units.coe_map,
    MonoidHom.coe_ofClass]
  rfl

theorem root_valuation (a : Tame (p := p) s) (h : 2 < p) {v : R} (nv : v ≠ 0)
    {z : SeparableClosure R} (n : z^2 = algebraMap R (SeparableClosure R) v) :
    s z = z ↔ (2:ℤ) ∣ v.valuation := by
  obtain ⟨x,u⟩ := rep (Units.mk0 v nv)
  exact (scalar_root n u s).symm.trans (a.eval h u)

theorem root_silent (h : 2 < p) {v : R} (nv : v ≠ 0)
    {z : SeparableClosure R} (n : z^2 = algebraMap R (SeparableClosure R) v)
    (l : (2:ℤ) ∣ v.valuation) (g : G) (k : g ∈ inert R) : g z = z := by
  obtain ⟨x,u⟩ := rep (Units.mk0 v nv)
  exact (scalar_root n u g).mp (((inertia_iff h u).mpr l) g k)

theorem root_square (b : Generator (p := p) t) (h : 2 < p)
    {v : R} (nv : v ≠ 0) {z : SeparableClosure R} (n : z^2 = algebraMap R (SeparableClosure R) v)
    (l : (2:ℤ) ∣ v.valuation) : t z = z ↔ IsSquare v := by
  obtain ⟨x,u⟩ := rep (Units.mk0 v nv)
  rw [← scalar_root n u,b.trivial x ((inertia_iff h u).mpr l),u,value_zero_iff]
  rfl

end ResiduePair
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.ResiduePairTest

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

theorem rep (v : Rˣ) : ∃ x : C, H1pi _ _ x = value v :=
  QuotientAddGroup.mk'_surjective _ _

theorem scalar (x : C) : ∃ v : Rˣ, H1pi _ _ x = value v := by
  obtain ⟨v,f⟩ := kummerMap_surjective (two_unit R) (Multiplicative.ofAdd (H1pi _ _ x))
  exact ⟨v,congrArg Multiplicative.toAdd f.symm⟩

theorem inertia_iff (h : 2 < p) {v : Rˣ} {x : C} (f : H1pi _ _ x = value v) :
    (∀ s ∈ inert R, x.val s = 0) ↔ (2:ℤ) ∣ (v:R).valuation := by
  rw [← test_inert,f,inert_value h]

theorem une {K : Type} [Field K] (a : Kˣ) : (a:K) ≠ 0 := a.ne_zero

theorem val_mul (a b : Rˣ) :
    ((a*b:Rˣ):R).valuation = (a:R).valuation + (b:R).valuation :=
  Padic.valuation_mul (une a) (une b)

theorem inertia_choice (h : 2 < p) : ∃ s : G, Tame s := by
  let a := Units.mk0 (p:R) (by exact_mod_cast ppr.out.ne_zero)
  obtain ⟨x,k⟩ := rep a
  have v : (a:R).valuation = 1 := Padic.valuation_p
  have z : ¬ ∀ s ∈ inert R, x.val s = 0 := by
    rw [inertia_iff h k,v]
    decide
  push Not at z
  obtain ⟨s,hs,t⟩ := z
  refine ⟨s,hs,?_⟩
  intro y e
  obtain ⟨b,u⟩ := scalar y
  rw [inertia_iff h u]
  by_contra ne
  have j : H1pi _ _ (x+y) = value (a*b) := by
    change H1pi _ _ x + H1pi _ _ y = _
    rw [k,u]
    unfold value
    rw [map_mul]
    rfl
  have r : (2:ℤ) ∣ ((a*b:Rˣ):R).valuation := by
    rw [val_mul,v]
    omega
  have l := ((inertia_iff h j).mpr r) s hs
  change x.val s + y.val s = 0 at l
  rw [e,add_zero] at l
  exact t l

variable {s t : AbsoluteGaloisGroup ℚ_[p]}

theorem Tame.trivial (a : Tame (p := p) s) (x : C) :
    x.val s = 0 ↔ ∀ g ∈ inert R, x.val g = 0 := ⟨a.2 x,fun h => h s a.1⟩

theorem Tame.eval (a : Tame (p := p) s) (h : 2 < p) {v : Rˣ} {x : C}
    (f : H1pi _ _ x = value v) :
    x.val s = 0 ↔ (2:ℤ) ∣ (v:R).valuation := (a.trivial x).trans (inertia_iff h f)

theorem Generator.trivial (b : Generator (p := p) t) (x : C) (e : ∀ s ∈ inert R, x.val s = 0) :
    x.val t = 0 ↔ H1pi _ _ x = 0 := by
  constructor
  · intro m
    have r : x = 0 := by
      apply Subtype.ext
      apply eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top x.property
        (show (0:C).val ∈ _ from (0:C).property) b
      rintro g (k|k)
      · exact k.symm ▸ m
      exact e g k
    rw [r]; rfl
  intro m
  rw [show x = 0 from inj (p := p) (a₂ := (0:C)) m]
  rfl

end ResiduePair
end
end CasselsRelations.Arith

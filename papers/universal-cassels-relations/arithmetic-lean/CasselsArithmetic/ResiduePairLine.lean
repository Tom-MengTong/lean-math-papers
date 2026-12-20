module

public import CasselsArithmetic.ResiduePairBit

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

def Split (X : WeierstrassCurve R) : Prop :=
  ∀ (g : G) (x : X.TorsionCoeff 2), g • x = x

def proj (a : Split X) (P₀ : M) (x : Z) : C :=
  ⟨W P₀ ∘ x.val,mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp
    (mem_Z1_iff.mp x.property).1,by
      intro g h
      simp only [Function.comp_apply,(mem_Z1_iff.mp x.property).2 g h,map_add,
        a g (x.val h),fixed]
    ⟩⟩

theorem proj_def (a : Split X) (P₀ : M) (x : Z) (g : G) :
    val₂ R ((proj a P₀ x).val g) = bit X P₀ (x.val g) := rfl

theorem Tame.plane (a : Split X) (k : Tame (p := p) s) (x : Z) (e : x.val s = 0) :
    ∀ g ∈ inert R, x.val g = 0 := by
  intro g hg
  apply separate
  intro y
  have v := k.2 (proj a y x) (by change W y (x.val s) = 0; rw [e,map_zero]) g hg
  rw [← proj_def a,v,map_zero]

theorem Generator.line (a : Split X) (k : Generator (p := p) t) (x : Z)
    (e : ∀ σ ∈ inert R, x.val σ = 0) (q : x.val t ≠ 0) (g : G) :
    x.val g = 0 ∨ x.val g = x.val t := by
  let h := proj a (x.val t) x
  have n : ∀ σ ∈ inert R, h.val σ = 0 := by
    intro σ j
    change W (x.val t) (x.val σ) = 0
    rw [e σ j,map_zero]
  have l : h.val t = 0 := torsionCoeffWeilPairing_self _ _ _ _
  have i := (k.trivial h n).mp l
  have w : h = 0 := inj (p := p) (a₂ := (0:C)) i
  rw [← test_ker q,← bit_test q,← proj_def a]
  exact (val₂_zero _).mpr (show h.val g = 0 from by rw [w];rfl)

omit [X.IsElliptic] in
theorem Generator.zero (k : Generator (p := p) t) (x : Z)
    (e : ∀ σ ∈ inert R, x.val σ = 0) (q : x.val t = 0) : x = 0 := by
  apply Subtype.ext
  apply eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top x.property
    (show (0:Z).val ∈ _ from (0:Z).property) k
  rintro g (j|j)
  · exact j.symm ▸ q
  exact e g j

def onto (u : M) : U →+ M :=
  AddMonoidHom.mk' (fun a => if val₂ R a = 0 then 0 else u) (by
    intro x y
    rw [map_add]
    rcases binary (val₂ R x) with h|h <;> rcases binary (val₂ R y) with k|k <;>
      simp [h,k,two_zero,show (1:F)+1 = 0 by decide])

def retract (a : Split X) (u : M) (x : C) : Z :=
  ⟨onto u ∘ x.val,mem_Z1_iff.mpr ⟨continuous_of_discreteTopology.comp
    (mem_Z1_iff.mp x.property).1,by
      intro g h
      simp only [Function.comp_apply,(mem_Z1_iff.mp x.property).2 g h,map_add,fixed,
        a g (onto u (x.val h))]
    ⟩⟩

theorem project (a : Split X) {v u : M} (j : bit X v u = 1) (y : Z) (g : G) :
    W v ((retract a u (proj a v y)).val g) = W v (y.val g) := by
  apply val₂_inj
  change bit X v (if bit X v (y.val g) = 0 then 0 else u) = bit X v (y.val g)
  rcases binary (bit X v (y.val g)) with l|l <;> simp [j,l]

end ResiduePair
end
end CasselsRelations.Arith

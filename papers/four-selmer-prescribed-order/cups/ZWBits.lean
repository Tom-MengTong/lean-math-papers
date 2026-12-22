import ZUChar
import CasselsArithmetic.BitHasseCup

/-! Quadratic characters in the cohomological cup convention. It is
enough to know a character on a subgroup of index at most two. -/
noncomputable section
open TauCeti ContCohomology CasselsRelations.Arith
namespace FourSelmer.Bridge
open BitHasse

theorem either {G : Type*} [Mul G] (a f b : G → Bit)
    (ha : ∀ g h, a (g*h) = a g + a h)
    (hf : ∀ g h, f (g*h) = f g + f h)
    (hb : ∀ g h, b (g*h) = b g + b h)
    (k : ∀ g, a g = 0 → f g = b g) :
    f = b ∨ ∀ g, f g = a g + b g := by
  by_cases h : f = b
  · exact Or.inl h
  obtain ⟨g,d⟩ := Function.ne_iff.mp h
  have e := (bits (a g)).resolve_left (fun m => d (k _ m))
  right
  intro x
  rcases bits (a x) with i|i
  · rw [i,zero_add,k x i]
  have t := k (g*x) (by rw [ha,e,i];decide)
  rw [hf,hb] at t
  rw [i]
  exact (show ∀ r s u v : Bit, r ≠ s → r+u=s+v → u=1+v by decide) _ _ _ _ d t

variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
local notation "U" => KummerCoeff K 2
local notation "H" => Z1 G U

theorem scalar (v : Kˣ) :
    ∃ y : H, H1pi _ _ y = value v ∧
      ∀ g : G, Sees (K:=K) g (algebraMap K L v) (label y g) := by
  obtain ⟨z,j⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L (v:K)) (by decide : 0 < 2)
  have nz : z ≠ 0 := fun h => v.ne_zero
    ((map_eq_zero_iff _ (algebraMap K L).injective).mp (by rw [← j,h];norm_num))
  let a := Units.mk0 z nz
  have p : a^2 = Units.map (algebraMap K L).toMonoidHom v :=
    Units.ext (by rw [Units.val_pow_eq_pow_val];exact j)
  let y : H := ⟨TauCeti.kummerCocycle p,TauCeti.kummerCocycle_mem_Z1 p⟩
  refine ⟨y,?_,?_⟩
  · rw [value,kummerMap_eq_kummerCocycleClass _ p,kummerCocycleClass_def]
  intro g
  have f : label y g = 0 ↔ g z = z := by
    rw [label_zero]
    change TauCeti.kummerCocycle p g = 0 ↔ _
    rw [TauCeti.kummerCocycle_eq_zero_iff,Units.ext_iff,AlgEquiv.smul_units_def,Units.coe_map,
      MonoidHom.coe_ofClass]
    rfl
  refine ⟨z,j,?_⟩
  rcases bits (label y g) with t|t
  · rw [t,eps_zero,one_mul,f.mp t]
  rw [t,eps_one,neg_one_mul]
  have e : (g z)^2 = z^2 := by rw [←map_pow,j,g.commutes]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (fun r => one_ne_zero (t.symm.trans (f.mpr r)))

theorem scalar_unique {f : G → Bit} {v : Kˣ}
    (d : ∀ g : G, Sees (K:=K) g (algebraMap K L v) (f g)) :
    ∃ y : H, H1pi _ _ y = value v ∧ ∀ g, label y g = f g := by
  obtain ⟨y,i,w⟩ := scalar v
  exact ⟨y,i,fun g => (w g).unique (d g) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr v.ne_zero)⟩

#print axioms either
#print axioms scalar_unique
end FourSelmer.Bridge

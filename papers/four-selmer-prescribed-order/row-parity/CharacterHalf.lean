import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace FourSelmer.Character
abbrev T := AddCircle (1:ℚ)
variable {H : Type} [AddCommGroup H]

/-- A character trivial on H[2] has a half. First define it on 2H, then
extend using the injectivity of the rational circle as a Z-module. -/
theorem half (f : H →+ T) (h : ∀ x : H, (2:ℕ) • x = 0 → f x = 0) :
    ∃ g : H →+ T, (2:ℕ) • g = f := by
  let d : H →+ H := nsmulAddMonoidHom 2
  let p := d.rangeRestrict
  have hp : Function.Surjective p := d.rangeRestrict_surjective
  have hk : p.ker ≤ f.ker := fun x hx => h x (congrArg Subtype.val (show p x = 0 from hx))
  let e := AddMonoidHom.liftOfSurjective (G₃ := T) p hp
  let c := e ⟨f,hk⟩
  have hc : c.comp p = f := congrArg Subtype.val (e.symm_apply_apply ⟨f,hk⟩)
  obtain ⟨g,hg⟩ := CharacterModule.dual_surjective_of_injective d.range.subtype.toIntLinearMap
    Subtype.val_injective c
  refine ⟨g,?_⟩
  ext x
  have hh : g ((2:ℕ) • x) = c (p x) := DFunLike.congr_fun hg (p x)
  change (2:ℕ) • (g x) = f x
  rw [← map_nsmul,hh]
  exact DFunLike.congr_fun hc x

def bit (a : T) : ZMod 2 := if a = 0 then 0 else 1

lemma bit_zero (a : T) : bit a = 0 ↔ a = 0 := by simp [bit]

lemma bit_add {a b : T} (ha : (2:ℕ) • a = 0) (hb : (2:ℕ) • b = 0) :
    bit (a+b) = bit a + bit b := by
  by_cases h : a = 0
  · simp [h,bit]
  by_cases k : b = 0
  · simp [k,bit]
  have he : a = b := by
    obtain ⟨i,hi,hi'⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1:ℚ)) (by decide : 0 < 2)).mp ha
    obtain ⟨j,hj,hj'⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1:ℚ)) (by decide : 0 < 2)).mp hb
    interval_cases i <;> interval_cases j <;> simp_all
  subst b
  rw [← two_nsmul,ha,bit,ite_eq_left rfl,bit,ite_eq_right h]
  decide
#print axioms half
end FourSelmer.Character

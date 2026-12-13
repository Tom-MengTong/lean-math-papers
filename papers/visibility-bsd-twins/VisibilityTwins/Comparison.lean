module

public import VisibilityTwins.RationalPoints
public import VisibilityTwins.Witness
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-! Three-divisibility and the abstract linear algebra of the comparison.
The final result is conditional on the displayed cohomological and parity
hypotheses. The groups modeling cohomology are parameters. -/
namespace VisibilityTwins
open WeierstrassCurve Affine

/-- The rational points on the auxiliary curve do not form a 3-divisible
group. This does not say that the explicit point is itself indivisible. -/
theorem Input.aux_not_three_divisible (i : Input) :
    ∃ P : (Aux (i.D:ℚ)).Point, ∀ Q, P ≠ (3:ℕ) • Q := by
  by_contra! hs
  let W := Aux (i.D:ℚ)
  have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr (aux_smooth i.D_ne))
  obtain ⟨c,hc⟩ := approx_parallelogram_law W
  apply i.witness_infinite
  apply torsion_by_growth Point.naiveHeight (finite_naiveHeight_le W) 1 3
    (by decide) (by decide) 9 (3*c+2*(0:W.Point).naiveHeight) (by norm_num)
  · intro Q
    have h₁ := (abs_le.mp (hc Q Q)).1
    have h₂ := (abs_le.mp (hc (Q+Q) Q)).1
    rw [sub_self] at h₁
    rw [add_sub_cancel_right] at h₂
    rw [show (3:ℕ) = 2+1 by rfl,add_smul,one_smul,two_smul]
    linarith
  · simpa only [one_smul] using hs

namespace Comparison
open Module

variable {H L A A' : Type*}
variable [AddCommGroup H] [Module (ZMod 3) H] [AddCommGroup L] [Module (ZMod 3) L]
variable [AddCommGroup A] [Module (ZMod 3) A] [AddCommGroup A'] [Module (ZMod 3) A']

/-- T stands for the common conditions away from 3 and U for the local
subspace at 3. -/
def cut (T : Submodule (ZMod 3) H) (loc : H →ₗ[ZMod 3] L) (U : Submodule (ZMod 3) L) :=
  T ⊓ U.comap loc

variable (T : Submodule (ZMod 3) H) (loc : H →ₗ[ZMod 3] L)
variable (U V : Submodule (ZMod 3) L)
variable [Module.Finite (ZMod 3) (cut T loc U)] [Module.Finite (ZMod 3) (cut T loc V)]
variable [Module.Finite (ZMod 3) V]

/-- The dimension loss is at most the dimension of the auxiliary local
condition, even if the ambient spaces H and L are infinite-dimensional. -/
theorem bound :
    finrank (ZMod 3) (cut T loc V) ≤
      finrank (ZMod 3) (cut T loc U) + finrank (ZMod 3) V := by
  let f : cut T loc V →ₗ[ZMod 3] V :=
    (loc.domRestrict (cut T loc V)).codRestrict V (fun x => x.property.2)
  let j : LinearMap.ker f →ₗ[ZMod 3] cut T loc U :=
    ((cut T loc V).subtype.comp (LinearMap.ker f).subtype).codRestrict (cut T loc U) (by
      intro x
      refine ⟨x.val.property.1,?_⟩
      change loc x.val.val ∈ U
      have e : loc x.val.val = 0 := congrArg Subtype.val (show f x.val = 0 from x.property)
      rw [e]
      exact U.zero_mem)
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun t : cut T loc U => t.val) h))
  have hk := LinearMap.finrank_le_finrank_of_injective hj
  have hr := (LinearMap.range f).finrank_le
  have he := f.finrank_range_add_finrank_ker
  omega

omit [Module.Finite (ZMod 3) (cut T loc U)] [Module.Finite (ZMod 3) (cut T loc V)]
  [Module.Finite (ZMod 3) V] in
lemma three_zero (a : A) : (3:ℕ) • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod 3),ZMod.natCast_self,zero_smul]

/-- Instantiate the rank and point computations. All Selmer and Sha inputs
that still need arithmetic justification appear explicitly below. -/
theorem transfer (i : Input) (small : finrank (ZMod 3) V ≤ 1)
    (evenE : Even (finrank (ZMod 3) (cut T loc U)))
    (evenF : Even (finrank (ZMod 3) (cut T loc V)))
    (κF : (Aux (i.D:ℚ)).Point →+ cut T loc V)
    (kerF : ∀ P, κF P = 0 → ∃ Q, P = (3:ℕ) • Q)
    (κE : (E (i.D:ℚ)).Point →+ cut T loc U)
    (πE : cut T loc U →ₗ[ZMod 3] A)
    (exactE : ∀ x, πE x = 0 → ∃ P, κE P = x)
    (φ : A →ₗ[ZMod 3] A') (dual : A' →ₗ[ZMod 3] A)
    (comp : ∀ x, dual (φ x) = (2:ℕ) • x) :
    ∃ f : (Fin 2 → ZMod 3) →ₗ[ZMod 3] A, Function.Injective f ∧
      Function.Injective (φ.comp f) := by
  obtain ⟨P,hp⟩ := i.aux_not_three_divisible
  have hn : κF P ≠ 0 := by
    intro h
    obtain ⟨Q,hq⟩ := kerF P h
    exact hp Q hq
  have hpos : 0 < finrank (ZMod 3) (cut T loc V) :=
    finrank_pos_iff.mpr ⟨_,_,hn⟩
  have he : finrank (ZMod 3) (Fin 2 → ZMod 3) ≤ finrank (ZMod 3) (cut T loc U) := by
    have := bound T loc U V
    obtain ⟨k,hk⟩ := evenE
    obtain ⟨j,hj⟩ := evenF
    rw [finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp he
  have hπ : Function.Injective πE := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨R,rfl⟩ := exactE x hx
    have hr := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard R)
    rw [i.rational_card.1] at hr
    have h3 : (3:ℕ) • R = R := by
      rw [show (3:ℕ) = 2+1 by rfl,add_smul,hr,one_smul,zero_add]
    calc
      κE R = κE ((3:ℕ) • R) := by rw [h3]
      _ = 0 := by rw [map_nsmul,three_zero]
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    have h2 := comp x
    rw [hx,map_zero] at h2
    have h3 := three_zero x
    rwa [show (3:ℕ) = 2+1 by rfl,add_smul,← h2,one_smul,zero_add] at h3
  exact ⟨πE.comp f,hπ.comp hf,hφ.comp (hπ.comp hf)⟩

end Comparison
end VisibilityTwins

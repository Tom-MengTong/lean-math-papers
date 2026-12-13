module

public import VisibilityTwins.Transfer
public import VisibilityTwins.AtThree

@[expose] public section

/-! Galois compatibility of the three-torsion isomorphism and its local
consequence. The automorphism acts on coordinates, fixing the twist. -/
namespace VisibilityTwins
open WeierstrassCurve Affine
open Affine.Point (some)
variable {K : Type*} [Field K] {a b x y : K} (σ : K ≃+* K)

lemma conjugate_ns (ha : σ a = a) (hb : σ b = b) (h : (C a b).Nonsingular x y) :
    (C a b).Nonsingular (σ x) (σ y) := by
  rw [nonsingular_iff', equation] at *
  refine ⟨?_, ?_⟩
  · simpa only [map_pow,map_mul,map_add,ha,hb] using congrArg σ h.1
  · simp only [C,zero_mul,add_zero] at *
    rcases h.2 with h₁|h₂
    · exact Or.inl (by simpa only [map_add,map_mul,map_sub,map_pow,map_ofNat,
        map_zero,ha,hb] using (map_ne_zero_iff σ σ.injective).mpr h₁)
    · exact Or.inr (by simpa using (map_ne_zero_iff σ σ.injective).mpr h₂)

def conjugate (ha : σ a = a) (hb : σ b = b) : (C a b).Point → (C a b).Point
  | .zero => 0
  | .some _ _ h => .some _ _ (conjugate_ns σ ha hb h)

variable [CharZero K] [DecidableEq K] {D : K}

lemma conjugate_three (ha : σ a = a) (hb : σ b = b) {P : (C a b).Point}
    (hp : (3:ℕ) • P = 0) : (3:ℕ) • conjugate σ ha hb P = 0 := by
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have he := (triple_some h).mp hp
    apply (triple_some _).mpr
    simpa only [psi,map_pow,map_mul,map_add,map_sub,map_zero,map_ofNat,ha,hb]
      using congrArg σ he

def conjThree (ha : σ a = a) (hb : σ b = b) (P : threeKernel (C a b).Point) :
    threeKernel (C a b).Point :=
  ⟨conjugate σ ha hb P.val, conjugate_three σ ha hb P.property⟩

def conjE (hs : σ D = D) (P : threeKernel (E D).Point) : threeKernel (E D).Point :=
  conjThree σ (by simp [hs,map_ofNat]) (by simp [hs,map_ofNat]) P

def conjAux (hs : σ D = D) (P : threeKernel (Aux D).Point) : threeKernel (Aux D).Point :=
  conjThree σ (by simp [hs,map_ofNat]) (by simp [hs,map_ofNat]) P

/-- This holds for every field automorphism fixing D, in particular for every
Galois automorphism over the rationals when D is an integer. -/
theorem Hessian.equivariant (hD : D ≠ 0) (hs : σ D = D)
    (P : threeKernel (E D).Point) :
    threeEquiv hD (conjE σ hs P) = conjAux σ hs (threeEquiv hD P) := by
  apply Subtype.ext
  rcases P with ⟨(_ | ⟨x,y,h⟩),hp⟩
  · rfl
  · refine (some.injEq ..).mpr ⟨?_,?_⟩
    · simp [X,z,hs,map_ofNat]
    · simp [Y,z,hs,map_ofNat]

open scoped Classical in
theorem Input.aux_no_three_torsion (i : Input)
    (P : (Aux (i.D:ℚ_[3])).Point) (hp : (3:ℕ) • P = 0) : P = 0 := by
  let e := Hessian.threeEquiv (show (i.D:ℚ_[3]) ≠ 0 by exact_mod_cast i.D_pos.ne')
  let Q := e.symm ⟨P,hp⟩
  have hq : Q = 0 := Subtype.ext (i.no_three_torsion Q.val Q.property)
  have he : e Q = ⟨P,hp⟩ := e.apply_symm_apply _
  rw [hq,map_zero] at he
  exact (congrArg Subtype.val he).symm

end VisibilityTwins

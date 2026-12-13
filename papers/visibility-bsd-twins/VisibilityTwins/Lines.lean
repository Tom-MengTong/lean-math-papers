module

public import VisibilityTwins.Galois
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-! No Galois-stable line in the three-torsion. A projective root test
modulo 7 replaces any appeal to a Frobenius trace formula. -/
namespace VisibilityTwins.Lines
open WeierstrassCurve Affine
open Affine.Point (some X_eq_iff)

def hom {R : Type*} [CommRing R] (a b m n : R) :=
  3*m^4+4*a*m^3*n+6*b*m^2*n^2-b^2*n^4

def Test (a b : ℤ) :=
  ∀ m n : ZMod 7, hom (a:ZMod 7) b m n = 0 → m = 0 ∧ n = 0

set_option maxHeartbeats 500000 in
theorem tests : Test 25350 2471625 ∧ Test (-50700) 632736000 ∧ Test (-199290) 9930136905 := by
  unfold Test
  push_cast
  reduce_mod_char
  decide

lemma no_root {a b : ℤ} (ht : Test a b) (x : ℚ) : psi (a:ℚ) b x ≠ 0 := by
  intro hx
  have h0 : hom a b x.num (x.den:ℤ) = 0 := by
    suffices h : hom (a:ℚ) b x.num x.den = 0 by
      unfold hom at *
      exact_mod_cast h
    have hn : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
    have e : psi (a:ℚ) b ((x.num:ℚ)/x.den) = 0 := by rwa [Rat.num_div_den]
    unfold psi at e
    field_simp at e
    unfold hom
    linear_combination e
  have he : hom (a:ZMod 7) b x.num x.den = 0 := by
    have e := congrArg (Int.castRingHom (ZMod 7)) h0
    simpa [hom,map_ofNat] using e
  obtain ⟨hm,hn⟩ := ht _ _ he
  have hmm : 7 ∣ x.num.natAbs := by
    have hi : (7:ℤ) ∣ x.num := by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hm
    exact Int.natAbs_dvd_natAbs.mpr hi
  have hnn : 7 ∣ x.den := (ZMod.natCast_eq_zero_iff ..).mp hn
  have : (7:ℕ) ∣ 1 := x.reduced ▸ (Nat.dvd_gcd hmm hnn)
  omega

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [IsGalois ℚ K]

lemma no_fixed_x {a b : ℤ} (ht : Test a b) {D : ℤ} (hD : D ≠ 0)
    {x : K} (hp : psi ((a:K)*D) ((b:K)*(D:K)^2) x = 0)
    (hg : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : False := by
  have hd : (D:K) ≠ 0 := by exact_mod_cast hD
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) (x/(D:K))).mpr
    (fun σ => by rw [map_div₀,hg σ,map_intCast])
  apply no_root ht r
  apply (algebraMap ℚ K).injective
  unfold psi at *
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_zero,hr,map_intCast]
  field_simp
  linear_combination hp

variable [DecidableEq K]

/-- The action on a generator of a line of order three has only two choices. -/
def Stable {a b : K} (ha : ∀ σ : K ≃ₐ[ℚ] K, σ a = a)
    (hb : ∀ σ : K ≃ₐ[ℚ] K, σ b = b) (P : (C a b).Point) :=
  ∀ σ : K ≃ₐ[ℚ] K, conjugate σ.toRingEquiv (ha σ) (hb σ) P = P ∨
    conjugate σ.toRingEquiv (ha σ) (hb σ) P = -P

theorem no_line {a b : ℤ} (ht : Test a b) {D : ℤ} (hD : D ≠ 0)
    {P : (C ((a:K)*D) ((b:K)*(D:K)^2)).Point}
    (hp : (3:ℕ) • P = 0)
    (hs : Stable (by intro σ; simp) (by intro σ; simp) P) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    apply no_fixed_x (K:=K) ht hD ((triple_some h).mp hp)
    intro σ
    exact X_eq_iff.mpr (hs σ)

end VisibilityTwins.Lines

import ZUGamma
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic

/-! Square-root tests for one automorphism. Products with squares of
elements fixed by that automorphism do not affect the tests. -/
noncomputable section
open TauCeti
namespace FourSelmer.Bridge
variable {K : Type} [Field K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K
def Sees (g : G) (x : L) (i : Bit) : Prop :=
  ∃ z : L, z^2 = x ∧ g z = eps i * z

variable {g : AbsoluteGaloisGroup K} {x y q ℓ c : SeparableClosure K} {i j : Bit}

theorem Sees.root (h : Sees (K:=K) g x i) {z : L} (t : z^2 = x) : g z = eps i * z := by
  obtain ⟨w,e,a⟩ := h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (t.trans e.symm) with rfl|rfl
  · exact a
  rw [map_neg,a,mul_neg]

theorem Sees.unique [CharZero K] (a : Sees (K:=K) g x i) (b : Sees (K:=K) g x j) (n : x ≠ 0) :
    i = j := by
  obtain ⟨z,e,t⟩ := a
  have h : z ≠ 0 := fun p => n (by rw [←e,p];simp)
  exact eps_inj (mul_right_cancel₀ h (t.symm.trans (b.root e)))

theorem Sees.mul (u : Sees (K:=K) g x i) (v : Sees (K:=K) g y j) : Sees (K:=K) g (x*y) (i+j) := by
  obtain ⟨a,p,e⟩ := u
  obtain ⟨b,r,k⟩ := v
  exact ⟨a*b,by rw [mul_pow,p,r],by rw [map_mul,e,k,eps_mul];ring⟩

theorem Sees.unwrap (u : Sees (K:=K) g (x*q^2) i) (e : g q = q) (r : q ≠ 0) : Sees (K:=K) g x i := by
  obtain ⟨a,p,t⟩ := u
  exact ⟨a/q,by rw [div_pow,p,mul_div_cancel_right₀ _ (pow_ne_zero _ r)],
    by rw [map_div₀,t,e,mul_div_assoc]⟩

theorem Sees.line (u : Sees (K:=K) g x i) (r : x ≠ 0) (e : x*ℓ = c*q^2)
    (a : g ℓ = ℓ) (n : ℓ ≠ 0) (t : g q = q) : Sees (K:=K) g (c*ℓ) i := by
  have d : q ≠ 0 := fun p => mul_ne_zero r n (e.trans (by rw [p];simp))
  have h : Sees (K:=K) g (ℓ^2) 0 := ⟨ℓ,rfl,by simp [a]⟩
  have z := u.mul h
  rw [add_zero,show x*ℓ^2 = c*ℓ*q^2 by rw [mul_right_comm c,←e];ring] at z
  exact z.unwrap t d

theorem Sees.internal (u : Sees (K:=K) g (c*x) i) (v : Sees (K:=K) g (c*y) j)
    (e : g c = c) (r : c ≠ 0) : Sees (K:=K) g (x*y) (i+j) := by
  have z := u.mul v
  rw [show c*x*(c*y) = x*y*c^2 by ring] at z
  exact z.unwrap e r

#print axioms Sees.line
#print axioms Sees.internal
end FourSelmer.Bridge

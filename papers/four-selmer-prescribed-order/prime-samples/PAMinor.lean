import PAMass
import PAClasses

/-! One progression suffices for the lower bound. The target set
can contain additional progressions. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section
variable {B : Finset ℕ} {c p z : ℕ} {A x X : ℝ}

def inside (B : Finset ℕ) (c : ℕ) (x : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ x/2 < p ∧ (p:ℝ) ≤ x ∧ address B c p

lemma inside.odd (u : inside B c x p) (hc : c = 3 ∨ c = 5) : Odd p :=
  Nat.odd_iff.mpr (by have h := u.2.2.2.1; omega)

lemma inside.mem8 (u : inside B c x p) :
    p ∈ cell (c:ZMod 8) x := by
  obtain ⟨h1,h2,h3,h4,_⟩ := u
  exact (in_cell _ _ _).mpr ⟨h1,h2,h3,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (show p%8 = c%8 by omega)⟩

theorem many (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c = 3 ∨ c = 5)
    (hA : 0 ≤ A) :
    ∀ᶠ x : ℝ in atTop, ∀ (l k : ℤ) (P : Finset ℕ), l ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ l.natAbs → q ∣ modulus B) →
      (∀ p, inside B c x p →
        0 < l*(p:ℤ)+k ∧ (affineValue l k p:ℝ) ≤ A*x ∧
        (modulus B).Coprime (affineValue l k p) ∧ (Squarefree (affineValue l k p) → p ∈ P)) →
      density (modulus B)*x ≤ (P.card:ℝ)*log x := by
  have : NeZero (modulus B) := ⟨(modulus_conditions hb).1.ne'⟩
  obtain ⟨z,hz⟩ := address_exists hb hc
  let a : ZMod (modulus B) := z
  filter_upwards [sifted_lower (modulus B) hA,eventually_ge_atTop (1:ℝ)] with x e hx
  intro l k P hl sup T
  have v (p) (hp : p ∈ cell a x) : inside B c x p := by
    obtain ⟨h1,h2,h3,h4⟩ := (in_cell _ _ _).mp hp
    exact ⟨h1,h2,h3,hz.move ((ZMod.natCast_eq_natCast_iff _ _ _).mp h4)⟩
  have S : Slice a x A l k :=
    ⟨hz.unit hc hb,dvd_trans (by decide : 2 ∣ 8) (modulus_conditions hb).2.1,hl,sup,
      fun p hp => (T p (v p hp)).1,fun p hp => (T p (v p hp)).2.1,
      fun p hp => (T p (v p hp)).2.2.1⟩
  have i : sifted a x l k ⊆ P := by
    intro p hp
    obtain ⟨j,t⟩ := mem_filter.mp hp
    exact (T p (v p j)).2.2.2 t
  exact (e a l k S).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card i)) (log_nonneg hx))

lemma rescale {δ : ℝ} {n : ℕ} (hd : 0 < δ) (hx : 2 ≤ X)
    (hu : X ≤ 2*x) (hv : x ≤ 2*X)
    (hr : 4 / δ ≤ A) (e : δ*x ≤ (n:ℝ)*log x) :
    X ≤ A*log X*n := by
  have h : 0 < x := by linarith
  have hX : 0 < X := by linarith
  have hl : log x ≤ 2 * log X := by
    refine (log_le_log h hv).trans ?_
    rw [log_mul (by norm_num) hX.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hx]
  have t : 4 ≤ A*δ := (div_le_iff₀ hd).mp hr
  have u := log_nonneg (show 1 ≤ X by linarith)
  apply le_of_mul_le_mul_right _ hd
  linarith only [mul_le_mul_of_nonneg_right t (mul_nonneg u (Nat.cast_nonneg n)),
    mul_le_mul_of_nonneg_right hu hd.le,e,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)]

#print axioms many
#print axioms rescale
end
end FourSelmer.PrimeSample

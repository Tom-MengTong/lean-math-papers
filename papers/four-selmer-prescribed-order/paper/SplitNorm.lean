import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Local cancellation for a split norm, with a free spectator variable.
A nonsquare dilation on one factor is a permutation even on the zero
fiber. It changes the sign of the character and fixes the norm. -/
namespace FourSelmer.Replace
noncomputable section
variable {F : Type} [Field F]

def form (A : F) (z : F × F) := z.1^2 - A * z.2^2
def first (δ : F) (z : F × F) := z.1 + δ * z.2

def splitPair (δ : F) (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) : Equiv.Perm (F × F) where
  toFun z := (first δ z, z.1 - δ * z.2)
  invFun z := ((z.1 + z.2) / 2, (z.1 - z.2) / (2*δ))
  left_inv z := by
    ext <;> simp only [first] <;> field_simp <;> ring
  right_inv z := by
    ext <;> simp only [first] <;> field_simp <;> ring

def dilate (u : Fˣ) : Equiv.Perm (F × F) where
  toFun z := (↑u * z.1, ↑u⁻¹ * z.2)
  invFun z := (↑u⁻¹ * z.1, ↑u * z.2)
  left_inv z := by simp
  right_inv z := by simp

def move (δ : F) (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (u : Fˣ) :=
  (splitPair δ hδ h2).trans ((dilate u).trans (splitPair δ hδ h2).symm)

theorem split_move {δ : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (u : Fˣ) (z : F × F) :
    splitPair δ hδ h2 (move δ hδ h2 u z) = dilate u (splitPair δ hδ h2 z) :=
  Equiv.apply_symm_apply _ _

theorem move_form {δ A : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (h : δ^2 = A)
    (u : Fˣ) (z : F × F) : form A (move δ hδ h2 u z) = form A z := by
  have hf (v : F × F) :
      form A v = (splitPair δ hδ h2 v).1 * (splitPair δ hδ h2 v).2 := by
    change v.1^2 - A*v.2^2 = (v.1 + δ*v.2)*(v.1 - δ*v.2)
    rw [← h]
    ring
  rw [hf,split_move,hf z]
  change ((u : F) * _) * ((↑u⁻¹ : F) * _) = _
  rw [mul_mul_mul_comm,Units.mul_inv,one_mul]

variable [Fintype F] [DecidableEq F]

def splitChar (δ : F) (z : F × F) := (quadraticChar F (first δ z) : ℂ)

theorem sign_flip {δ : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0)
    {u : Fˣ} (hu : quadraticChar F u = -1) (z : F × F) :
    splitChar δ (move δ hδ h2 u z) = -splitChar δ z := by
  have he : first δ (move δ hδ h2 u z) = ↑u * first δ z :=
    congrArg Prod.fst (split_move hδ h2 u z)
  rw [splitChar,he,map_mul,hu,Int.cast_mul,Int.cast_neg,Int.cast_one,neg_one_mul]
  rfl

theorem norm_switch {δ A : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (h : δ^2 = A)
    (hF : ringChar F ≠ 2) :
    ∃ e : Equiv.Perm (F × F), (∀ z, form A (e z) = form A z) ∧
      ∀ z, splitChar δ (e z) = -splitChar δ z := by
  obtain ⟨u,hu⟩ := quadraticChar_exists_neg_one' hF
  exact ⟨move δ hδ h2 u, move_form hδ h2 h u, sign_flip hδ h2 hu⟩

/-- An arbitrary spectator includes a second pair, without any
condition that its norm parameter differ from A. -/
theorem split_zero {δ A : F} (hδ : δ ≠ 0) (h2 : (2:F) ≠ 0) (h : δ^2 = A)
    (hF : ringChar F ≠ 2) {Y : Type} [Fintype Y] (w : F → Y → ℂ) :
    ∑ z : (F × F) × Y, w (form A z.1) z.2 * splitChar δ z.1 = 0 := by
  obtain ⟨e,h1,h2'⟩ := norm_switch hδ h2 h hF
  have hs := (e.prodCongr (Equiv.refl Y)).sum_comp
    (fun z : (F × F) × Y => w (form A z.1) z.2 * splitChar δ z.1)
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,h1,h2',mul_neg,Finset.sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

#print axioms norm_switch
#print axioms split_zero
end
end FourSelmer.Replace

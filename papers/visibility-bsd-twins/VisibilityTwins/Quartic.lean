module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A homogeneous model for the two-isogeny covering, with the local
normalization proved over the actual p-adic fields. -/

namespace VisibilityTwins
namespace Quartic

/-- Here R = 390D and d is the square class. -/
def form {K : Type*} [CommRing K] (d R m n : K) :=
  (d*m^2 - 65*R*n^2)^2 - 65*(R*n^2)^2

theorem form_eq {K : Type*} [CommRing K] (d D m n : K) :
    form d (390*D) m n =
      d^2*m^4 - 50700*D*d*m^2*n^2 + 632736000*D^2*n^4 := by
  unfold form
  ring

def Soluble (K : Type*) [Field K] (d R : ℤ) : Prop :=
  ∃ m n w : K, (m ≠ 0 ∨ n ≠ 0) ∧ (d:K) * w^2 = form (d:K) R m n

open PadicInt

variable {p : ℕ} [Fact p.Prime]

/-- The primitive integral model. -/
def Local (p : ℕ) [Fact p.Prime] (d R : ℤ) : Prop :=
  ∃ m n w : ℤ_[p], (toZMod m ≠ 0 ∨ toZMod n ≠ 0) ∧
    (d:ℤ_[p]) * w^2 = form (d:ℤ_[p]) R m n

lemma kernel {x : ℤ_[p]} : toZMod x = 0 ↔ (p:ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, ker_toZMod, maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

lemma integral_square {d : ℤ} (hd : ¬(p:ℤ)^2 ∣ d) (w : ℚ_[p])
    (x : ℤ_[p]) (he : (d:ℚ_[p])*w^2 = x) : ‖w‖ ≤ 1 := by
  by_contra! h
  have hw : w ≠ 0 := norm_pos_iff.mp (by linarith)
  have ht : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  let t : ℤ_[p] := ⟨w⁻¹, ht.le⟩
  have hdt : (d:ℤ_[p]) = x*t^2 := by
    apply PadicInt.ext
    change (d:ℚ_[p]) = (x:ℚ_[p]) * (w⁻¹)^2
    rw [← he]
    field_simp
  apply hd
  rw [← pow_p_dvd_int_iff, hdt]
  rw [sq, sq]
  exact dvd_mul_of_dvd_right (mul_dvd_mul ((norm_lt_one_iff_dvd t).mp ht) ((norm_lt_one_iff_dvd t).mp ht)) _

lemma scale {d R : ℤ} {m n w : ℚ_[p]} (he : (d:ℚ_[p])*w^2 = form (d:ℚ_[p]) R m n)
    (t : ℚ_[p]) : (d:ℚ_[p])*(w*t^2)^2 = form (d:ℚ_[p]) R (m*t) (n*t) := by
  unfold form at *
  linear_combination t^4 * he

/-- Shared normalization for both homogeneous forms. -/
lemma normalize_binary {d : ℤ} {m n w : ℚ_[p]} (F : ℤ_[p] → ℤ_[p] → ℤ_[p])
    (hd : ¬(p:ℤ)^2 ∣ d) (hn : m ≠ 0 ∨ n ≠ 0)
    (rescale : ∀ (t : ℚ_[p]) (a b : ℤ_[p]), (a:ℚ_[p]) = m*t → (b:ℚ_[p]) = n*t →
      (d:ℚ_[p])*(w*t^2)^2 = F a b) :
    ∃ a b z : ℤ_[p], (toZMod a ≠ 0 ∨ toZMod b ≠ 0) ∧ (d:ℤ_[p])*z^2 = F a b := by
  suffices ∃ a b : ℤ_[p], ∃ z : ℚ_[p], (a = 1 ∨ b = 1) ∧
      (d:ℚ_[p])*z^2 = (F a b : ℤ_[p]) by
    obtain ⟨a,b,z,hunit,hz⟩ := this
    refine ⟨a,b,⟨z,integral_square hd z _ hz⟩,?_,PadicInt.ext hz⟩
    rcases hunit with rfl|rfl <;> simp
  rcases le_total ‖m‖ ‖n‖ with e|e
  · have hne : n ≠ 0 := by
      intro hn0
      rw [hn0, norm_zero, norm_le_zero_iff] at e
      exact hn.elim (· e) (· hn0)
    have hm : ‖m*n⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_le_one (norm_pos_iff.mpr hne)).mpr e
    refine ⟨⟨m*n⁻¹, hm⟩, 1, w*(n⁻¹)^2, Or.inr rfl, ?_⟩
    exact rescale _ _ _ rfl (mul_inv_cancel₀ hne).symm
  · have hme : m ≠ 0 := by
      intro hm0
      rw [hm0, norm_zero, norm_le_zero_iff] at e
      exact hn.elim (· hm0) (· e)
    have hnn : ‖n*m⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv]
      exact (div_le_one (norm_pos_iff.mpr hme)).mpr e
    refine ⟨1, ⟨n*m⁻¹, hnn⟩, w*(m⁻¹)^2, Or.inl rfl, ?_⟩
    exact rescale _ _ _ (mul_inv_cancel₀ hme).symm rfl

lemma normalize {d R : ℤ} (hd : ¬(p:ℤ)^2 ∣ d) (h : Soluble ℚ_[p] d R) :
    Local p d R := by
  obtain ⟨m,n,w,hn,he⟩ := h
  apply normalize_binary (m:=m) (n:=n) (w:=w) (form (d:ℤ_[p]) R) hd hn
  intro t a b ha hb
  have h1 := scale he t
  rw [← ha, ← hb] at h1
  exact h1

lemma positive {d R : ℤ} (hr : 0 < R) (hd : d ≠ 0) (h : Soluble ℝ d R) : 0 < d := by
  obtain ⟨m,n,w,hn,he⟩ := h
  by_contra! hneg
  have hd' : (d : ℝ) < 0 := by exact_mod_cast (lt_of_le_of_ne hneg hd)
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have ht : (0:ℝ) ≤ -(d:ℝ)*R*m^2*n^2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (neg_nonneg.mpr hd'.le) hr'.le) (sq_nonneg m)) (sq_nonneg n)
  have hp : 0 < ((d:ℝ)*m^2)^2 + ((R:ℝ)*n^2)^2 := by
    rcases hn with hm | hn
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
        (mul_ne_zero hd'.ne (pow_ne_zero 2 hm))) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero
        (mul_ne_zero hr'.ne' (pow_ne_zero 2 hn)))
  unfold form at he
  linarith only [he, hp, ht, sq_nonneg ((R:ℝ)*n^2), mul_nonpos_of_nonpos_of_nonneg hd'.le (sq_nonneg w)]

end Quartic
end VisibilityTwins

module

public import CasselsArithmetic.UpperEntryHalf

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame Delta Mixed
variable {D : ℕ} {g : Closure} (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

include hg
theorem flip : ∃ τ : G, τ g = -g := by
  have n : ¬ IsSquare (5:ℚ) := by
    intro q
    have v : (Units.mk0 (5:ℚ) (by norm_num) : ℚ) = 5 := rfl
    apply value_five_ne v
    rw [show (0:ScalarH ℚ) = value 1 by simp [value],value_eq_square,Units.val_one,mul_one,v]
    exact q
  obtain ⟨τ,t⟩ := Twist.flip_exists hg n
  exact ⟨τ,(sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg τ).trans hg.symm)).resolve_left t⟩

theorem real_subfield {z : Closure} {b : ℚ} (e : z^2 = algebraMap ℚ _ b)
    (a : ∀ σ : G, σ g = g → σ z = z) : 0 ≤ b := by
  obtain ⟨τ,t⟩ := flip hg
  have step (σ : G) (m : σ g = -g) : σ (τ z) = z :=
    a (σ*τ) (by simp [AlgEquiv.mul_apply,t,m])
  have k : (τ z)^2 = z^2 := by rw [← map_pow,e,AlgEquiv.commutes]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp k with j|j
  · apply IsSquare.nonneg
    apply Twist.down e
    intro σ
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm) with f|f
    · exact a σ f
    simpa only [j] using step σ f
  have sqb : IsSquare (b * 5) := by
    apply Twist.down (x := z*g) (by rw [mul_pow,e,hg,map_mul,map_ofNat])
    intro σ
    rw [map_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm) with f|f
    · rw [f,a σ f]
    have c := step σ f
    rw [j,map_neg] at c
    rw [f,mul_neg,← neg_mul,c]
  linarith [sqb.nonneg]

set_option maxHeartbeats 600000 in
theorem distinction (p : 0 < D) {τ : G} (e : τ g = -g) :
    ∃ σ : G, σ g = g ∧ σ (R D g * τ (R D g)) ≠ R D g * τ (R D g) := by
  by_contra! a
  have h : R D g ^ 2 = (D:Closure)*(10+2*g)*(4*g*D) := by
    rw [R,mul_pow,radU_sq,radV_sq]
  have k : (R D g * τ (R D g))^2 = algebraMap ℚ _ (-((80:ℚ)*D^2)^2) := by
    rw [mul_pow,← map_pow,h]
    simp only [map_mul,map_add,map_natCast,map_ofNat,map_neg,map_pow,e]
    ring_nf
    simp [show g^4 = 25 by linear_combination (g^2+5)*hg,hg]
    ring
  have v := real_subfield hg k a
  have w : (0:ℚ) < (80*D^2)^2 := by positivity
  linarith

end UpperEntry
end
end CasselsRelations.Arith

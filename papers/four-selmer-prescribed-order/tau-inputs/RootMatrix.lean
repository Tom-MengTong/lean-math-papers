import FourRoots
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace FourSelmer.Family

lemma not_sq_of_odd {p : ℕ} [Fact p.Prime] {a : ℚ}
    (h : padicValRat p a % 2 = 1) : ¬ IsSquare a := by
  rintro ⟨z,rfl⟩
  rw [← sq,padicValRat.pow] at h
  norm_num at h

theorem image_count {d P M : ℚ} {A : Type*} [AddCommGroup A]
    (k : (curve d P M).toAffine.Point →+ A)
    (hk : ∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    {p s : ℕ} [Fact p.Prime] [Fact s.Prime]
    (h11 : padicValRat p (-(2*d*P)) % 2 = 1)
    (h12 : padicValRat p (2*d*M) % 2 = 0)
    (h22 : padicValRat s (2*d*M) % 2 = 1) :
    Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4 := by
  refine kummer_four k hk hd hp hm hs ?_ (not_sq_of_odd h11) (not_sq_of_odd h22)
  apply not_sq_of_odd (p := p)
  have hx : -(2*d*P) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hd) hp)
  have hy : 2*d*M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hm
  rw [show -4*d^2*P*M = -(2*d*P) * (2*d*M) by ring,padicValRat.mul hx hy]
  omega
#print axioms image_count
end FourSelmer.Family

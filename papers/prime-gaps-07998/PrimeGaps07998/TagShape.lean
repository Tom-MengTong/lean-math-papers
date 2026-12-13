import PrimeGaps07998.SplitTotal

/-! Size contracts of the two tag coordinates. The third contract is used only after factoring the smooth shell. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Grouping

inductive Allowed (L t : ℝ) (a b : ℕ) : Prop
  | old (h : (a:ℝ) * b ≤ p L (t-0.800001)) : Allowed L t a b
  | wide {r : ℝ} (hr : 0.03 ≤ r) (hu : r ≤ 0.17) (ht : 0.800001+r ≤ t)
      (ha : (a:ℝ) ≤ p L (37*r/36)) (hb : b = 1) : Allowed L t a b
  | shell (ht : t = β) (ha : (a:ℝ) ≤ p L 0.17) (hb : (b:ℝ) ≤ p L 0.17)
      (hp : (a:ℝ)*b ≤ 2*p L H) : Allowed L t a b

inductive Shape (t u v : ℝ) : Prop
  | old (h : u+v ≤ t-0.800001) : Shape t u v
  | wide {r : ℝ} (hr : 0.03 ≤ r) (hu : r ≤ 0.17) (ht : 0.800001+r ≤ t)
      (ha : u ≤ 37*r/36) (hb : v ≤ 0) : Shape t u v
  | shell (ht : t = β) (ha : u ≤ 0.17) (hb : v ≤ 0.17)
      (hp : u+v ≤ H+0.00000001) : Shape t u v

variable {L c C t u v d x y : ℝ} {a b : ℕ}

theorem exponent_le (hl : 0 < L) (he : p L x ≤ p L y) : x ≤ y :=
  (mul_le_mul_iff_left₀ hl).mp (exp_le_exp.mp he)

theorem Allowed.shape (g : Allowed L t a b) (h : Ample L c C) (ha : p L u ≤ a)
    (hb : p L v ≤ b) : Shape t u v := by
  have hh := mul_le_mul ha hb (pos _ _).le (Nat.cast_nonneg _)
  rw [pmul] at hh
  cases g with
  | old hp => exact .old (exponent_le h.lp (hh.trans hp))
  | wide hr hu ht ha' hb' =>
    refine .wide hr hu ht (exponent_le h.lp (ha.trans ha')) (exponent_le h.lp ?_)
    simpa [hb',p] using hb
  | shell ht hx hy hp =>
    exact .shell ht (exponent_le h.lp (ha.trans hx)) (exponent_le h.lp (hb.trans hy))
      (exponent_le h.lp (hh.trans (hp.trans (h.shift (by unfold δ ρ α;linarith)))))

theorem Shape.cap (g : Shape t u v) (ht : t ≤ β) :
    u+v ≤ 0.20551 ∧ 1-t+u+v+0.00000001 ≤ 0.20561 := by
  unfold β at ht
  cases g with
  | old _ => constructor <;> linarith
  | wide => constructor <;> linarith
  | shell ht' _ _ hp =>
    unfold β at ht'
    unfold H at hp
    constructor <;> linarith

theorem Shape.high (g : Shape t u v)
    (hd : 0.1999995 < d)
    (hh : d ≤ 1-t+(u+v)+0.00000001) :
    HighSource d (u+v) ∧ u < lower d ∧ v < lower d ∧
      ((0.02997 ≤ u ∧ u ≤ 0.17473) ∨ (0.02997 ≤ v ∧ v ≤ 0.17473)) := by
  unfold lower α
  cases g with
  | old _ => linarith
  | @wide r hr hx ht ha hb =>
    exact ⟨.inl ⟨r,hr,hx,by linarith,by linarith⟩,by linarith,by linarith,
      .inl ⟨by linarith,by linarith⟩⟩
  | shell ht _ _ _ =>
    unfold β at ht
    refine ⟨.inr (by linarith),by linarith,by linarith,.inl ⟨by linarith,by linarith⟩⟩

end PrimeGaps.HB

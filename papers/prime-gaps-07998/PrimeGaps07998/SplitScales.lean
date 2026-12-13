import PrimeGaps07998.FreeSum
import PrimeGaps07998.GateNorm
import PrimeGaps07998.RankCost

/-! Strict room to round both subproducts. The independent coefficient bound precedes the crossing comparisons. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Grouping

structure SplitScale (x r : ℝ) : Prop where
  xp : 0 ≤ x
  rp : 0 ≤ r
  x1 : x ≤ 1-α
  rx : r+3/4*x ≤ 1-α/4

def domain (L x : ℝ) := Icc 1 ⌊p L (x+δ)⌋₊
variable {L c C x r y z : ℝ} {n : ℕ}

theorem domain_cap (h : Ample L c C) (hx : x ≤ 1) (hn : n ∈ domain L x) :
    (n:ℝ) ≤ p L 2 :=
  ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (pos _ _).le)).trans
    (pmono h.lp.le (by unfold δ ρ α;linarith))

theorem domain_mem (h : Ample L c C) (hn : 1 ≤ n) (hu : (n:ℝ) ≤ 2*p L x) :
    n ∈ domain L x :=
  mem_Icc.mpr ⟨hn,Nat.le_floor (hu.trans (h.shift (le_of_eq (add_comm _ _))))⟩

theorem SplitScale.size (g : SplitScale x r) (h : Ample L c C) :
    Ratios.Size (p L (x+δ)) (p L (r+δ)) (p L (α/32)) (exp L) := by
  obtain ⟨_,_,h₁,h₂⟩ := g
  apply Fejer.logarithmic_size h.lp.le (by norm_num [α])
  all_goals unfold δ ρ;unfold α at *;linarith

theorem Ample.split_price (h : Ample L c C) :
    Fejer.rectanglePrice L (α/32) ≤ B L^6*goal L := by
  have hl := h.lp
  have hp := bp L
  have hc : 0 ≤ Fejer.boundConstant := by linarith [Fejer.constant_lower]
  have he : exp ((1-2*(α/32))*L) ≤ goal L := pmono hl.le (by norm_num [ρ,α])
  have hh : 25*L^2 ≤ B L*(B L)^2 :=
    mul_le_mul (by linarith [h.big]) (pow_le_pow_left₀ hl.le h.bl _) (sq_nonneg _) hp.le
  unfold Fejer.rectanglePrice Fejer.uniform
  refine (mul_le_mul hh (mul_le_mul (mul_le_mul h.fc (pow_le_pow_left₀ hl.le h.bl 2)
    (sq_nonneg _) hp.le) he (exp_pos _).le (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem split_real (g : SplitScale x r) (h : Ample L c C) (e : Fejer.Ends L y z)
    {u v : ℕ → ℝ} (hu : ∀ n ∈ domain L x, |u n| ≤ B L^16)
    (hv : ∀ m ∈ domain L r, |v m| ≤ B L^16) :
    |∑ n ∈ domain L x, ∑ m ∈ domain L r, u n * v m * kernel y z n m| ≤ B L^38*goal L := by
  have ht := Fejer.uniform_rectangle e (by norm_num [α] : α/32 ≤ 1/400) (g.size h)
    (Nat.floor_le (pos _ _).le) (Nat.floor_le (pos _ _).le)
    (pone h.lp.le (add_nonneg g.xp delta_pos.le)) (pone h.lp.le (add_nonneg g.rp delta_pos.le))
    (by positivity : 0 ≤ B L^16) (by positivity : 0 ≤ B L^16)
    (V:=fun m => ↑(v m)) (W:=fun n => ↑(u n))
    (fun m hm => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hv m hm)
    (fun n hn => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hu n hn)
  have hh := ht.trans (mul_le_mul_of_nonneg_left h.split_price (by positivity))
  simp only [Fejer.rectangle,Fejer.each,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] at hh
  exact hh.trans_eq (by ring)

end PrimeGaps.HB

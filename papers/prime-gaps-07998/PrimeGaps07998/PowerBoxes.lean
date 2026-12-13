import PrimeGaps07998.Weil
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform control of all higher prime powers in (y, y+√y].
At most one integer power for any given exponent at least two can lie
in the box. We make no distinctness assumption on the prime bases. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Wings
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology

def Box (y : ℝ) (n : ℕ) : Prop := y < n ∧ (n:ℝ) ≤ y + Real.sqrt y
def wt (n : ℕ) : ℝ := Λ n / Real.sqrt n

theorem wt_nonneg (n : ℕ) : 0 ≤ wt n :=
  div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _)

theorem sqrt_small {y : ℝ} (hy : 1 ≤ y) : Real.sqrt y ≤ y := by
  nlinarith [Real.sq_sqrt (zero_le_one.trans hy),Real.sqrt_nonneg y]

theorem box_log {y : ℝ} (hy : 2 ≤ y) {n : ℕ} (hn : Box y n) :
    Real.log n ≤ Real.log y + Real.log 2 := by
  have hy' : 0 < y := by linarith
  rw [← Real.log_mul hy'.ne' (by norm_num)]
  exact Real.log_le_log (hy'.trans hn.1) (by linarith [hn.2,sqrt_small (show 1 ≤ y by linarith)])

theorem power_spacing {p q k : ℕ} (hp : p.Prime) (hpq : p < q) (hk : 2 ≤ k)
    {y : ℝ} (hy : 0 ≤ y) (h : Box y (p^k)) : ¬ Box y (q^k) := by
  intro hq
  have ht : y < (p:ℝ)^k := by simpa only [Nat.cast_pow] using h.1
  have hu : (q:ℝ)^k ≤ y + Real.sqrt y := by simpa only [Nat.cast_pow] using hq.2
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpq' : (p:ℝ)+1 ≤ q := by exact_mod_cast hpq
  have h1 : Real.sqrt y < (p:ℝ)^(k-1) := by
    rw [Real.sqrt_lt hy (by positivity),← pow_mul]
    exact ht.trans_le (pow_le_pow_right₀ hp' (by omega))
  have h2 : (p:ℝ)^k + (p:ℝ)^(k-1) ≤ (q:ℝ)^k := by
    have h3 := mul_le_mul hpq' (pow_le_pow_left₀ (Nat.cast_nonneg p)
      (show (p:ℝ) ≤ q by linarith) (k-1)) (by positivity) (by positivity)
    rw [add_mul,one_mul,← pow_succ',← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)] at h3
    exact h3
  linarith

theorem unique_power {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hk : 2 ≤ k)
    {y : ℝ} (hy : 0 ≤ y) (h1 : Box y (p^k)) (h2 : Box y (q^k)) : p = q := by
  rcases lt_trichotomy p q with h|h|h
  · exact (power_spacing hp h hk hy h1 h2).elim
  · exact h
  · exact (power_spacing hq h hk hy h2 h1).elim

theorem exponent_bound {p k : ℕ} (hp : p.Prime) {y : ℝ} (hy : 2 ≤ y) (hn : Box y (p^k)) :
    (k:ℝ) ≤ 4*Real.log y := by
  have h := box_log hy hn
  rw [Nat.cast_pow,Real.log_pow] at h
  have h1 := Real.log_le_log (by norm_num) hy
  have h2 : 1/2 ≤ Real.log p :=
    le_trans (by linarith [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le))
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)]

theorem high_count {y : ℝ} (hy : 2 ≤ y) (S : Finset ℕ) (h : ∀ n ∈ S, Box y n)
    (ht : ∀ n ∈ S, ¬ n.Prime) (hv : ∀ n ∈ S, Λ n ≠ 0) :
    (S.card:ℝ) ≤ 4 * Real.log y := by
  have hp (n) (hn : n ∈ S) : ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ p^k = n := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp (hv n hn))
    have hne : k ≠ 1 := fun h1 => ht _ hn (by rw [h1,pow_one]; exact hp)
    exact ⟨p,k,hp,by omega,rfl⟩
  choose! p k hk using hp
  let m := ⌊4 * Real.log y⌋₊
  have hc : S.card ≤ (Icc 1 m).card := by
    apply card_le_card_of_injOn k
    · intro i hi
      obtain ⟨hp,hk',he⟩ := hk i hi
      exact mem_Icc.mpr ⟨by omega,Nat.le_floor (exponent_bound hp hy (he.symm ▸ h i hi))⟩
    · intro i hi j hj he
      obtain ⟨hpi,hki,hei⟩ := hk i hi
      obtain ⟨hpj,_,hej⟩ := hk j hj
      rw [← he] at hej
      have he' := unique_power hpi hpj hki (show 0 ≤ y by linarith)
        (hei.symm ▸ h i hi) (hej.symm ▸ h j hj)
      rw [← hei,← hej,he']
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith))))

end PrimeGaps.Wings

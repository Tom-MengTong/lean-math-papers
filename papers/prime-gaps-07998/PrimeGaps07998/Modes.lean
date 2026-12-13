import PrimeGaps07998.CheckPoly
import PrimeGaps07998.Cosine

/-! Linear combination of the exact 325 modes. A special factor at zero
is used in both the integer and real calculations. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fourier.Cert
open Finset
open scoped Real

def blend (f : ℕ → ℝ) (j : ℕ) : List ℤ → ℝ
  | [] => 0
  | a::l => signed j a * f j + blend f (j+1) l

theorem blend_poly (l : List ℤ) (t : ℝ) :
    blend (fun k => Real.cos (2*π*t*k)) 0 l = poly l t := by
  have aux : ∀ (u : List ℤ) (j : ℕ), 0 < j →
      blend (fun k => Real.cos (2*π*t*k)) j u = 2 * cosTail j u t := by
    intro u
    induction u with
    | nil => intro j _; simp [blend,cosTail]
    | cons a l ih =>
      intro j hj
      rw [blend,cosTail,ih _ (by omega)]
      simp only [signed,ite_eq_right hj.ne',Int.cast_mul,Int.cast_ofNat]
      ring
  cases l with
  | nil => simp [blend,poly,cosTail]
  | cons a l =>
    rw [blend,aux _ _ (by norm_num),poly,cosTail]
    simp [signed]
    ring

theorem blend_sum (l : List ℤ) (j : ℕ) (f : ℕ → ℕ → ℝ) (s : Finset ℕ) :
    blend (fun k => ∑ n ∈ s, f n k) j l = ∑ n ∈ s, blend (f n) j l := by
  induction l generalizing j with
  | nil => simp [blend]
  | cons a l ih =>
    simp only [blend,ih,mul_sum,sum_add_distrib]

theorem blend_mul (l : List ℤ) (j : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    blend (fun k => f k * a) j l = blend f j l * a := by
  induction l generalizing j with
  | nil => simp [blend]
  | cons b l ih => rw [blend,blend,ih,add_mul,mul_assoc]

theorem moment_eq (i n j : ℕ) (l : List ℤ) :
    (moment i n j l:ℝ) =
      blend (fun k => k^n * (cosInt (phase i k n):ℝ)) j l := by
  induction l generalizing j with
  | nil => simp [moment,blend]
  | cons a l ih =>
    rw [moment,blend,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,
      Nat.cast_pow,ih,mul_assoc]

def gain (r j : ℕ) : List ℤ → ℕ
  | [] => 0
  | a::l => (signed j a).natAbs * j^r + gain r (j+1) l

set_option maxRecDepth 8192 in
theorem gain_zero : gain 0 0 nodes ≤ 10^14 := by decide +kernel

set_option maxRecDepth 8192 in
theorem gain_twelve : gain 12 0 nodes ≤ 5*10^35 := by decide +kernel

end PrimeGaps.Fourier.Cert

import PrimeGaps07998.Weil
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! SPECTRUM §§1–2. Inserting a finite pair of Dirichlet polynomials
into the formula for every zero, with both signs and all multiplicities.
The second argument s is +1 in the arithmetic insertion and −1 only
after majorization. These formulas need no asymptotic input. -/
noncomputable section
open Complex MeasureTheory Finset
namespace PrimeGaps

def translate (k : ℝ → ℂ) (r : ℝ) (u : ℝ) : ℂ := k (u + r)

theorem transform_translate (k : ℝ → ℂ) (r : ℝ) (z : ℂ) :
    transform (translate k r) z = transform k z * exp (-I * z * r) := by
  unfold transform
  rw [← integral_add_right_eq_self (fun u : ℝ => k u * exp (I * z * u)) r,
    ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change k (u + r) * exp (I * z * u) =
    k (u + r) * exp (I * z * (↑(u + r) : ℂ)) * exp (-I * z * r)
  rw [mul_assoc (k (u + r)), ← exp_add, ofReal_add]
  congr 2
  ring

def amp (a : Column) (d : ℕ) : ℂ := ↑(a d / Real.sqrt d : ℝ)

def pairTerms (N : ℕ) (a : Column) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, amp a d * amp a e * F d e

def shiftedRHS (N : ℕ) (a : Column) (s : ℝ) (k : ℝ → ℂ) : ℂ :=
  pairTerms N a fun d e => weilRHS (translate k (Real.log d + s * Real.log e))

def dirichletTerm (N : ℕ) (a : Column) (s : ℝ) (k : ℝ → ℂ) (ρ : StripZero) : ℂ :=
  zeroTerm k ρ * (polynomial N a ρ.val.im * polynomial N a (s * ρ.val.im))

theorem pair_identity (N : ℕ) (a : Column) (s : ℝ) (k : ℝ → ℂ) (ρ : StripZero) :
    dirichletTerm N a s k ρ =
      pairTerms N a (fun d e => zeroTerm (translate k (Real.log d + s * Real.log e)) ρ) := by
  unfold dirichletTerm polynomial pairTerms
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  rw [zeroTerm,zeroTerm,transform_translate,ofReal_add,ofReal_mul,ofReal_mul]
  rw [show -I * (ρ.val.im : ℂ) * ((Real.log d : ℂ) + s * (Real.log e : ℂ)) =
    -I * (ρ.val.im : ℂ) * (Real.log d : ℂ) +
    -I * ((s : ℂ) * (ρ.val.im : ℂ)) * (Real.log e : ℂ) by ring, exp_add]
  unfold amp
  ring

theorem RealWeil.translate_sum (hr : RealWeil) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) (r : ℝ) :
    HasSum (zeroTerm (translate k r)) (weilRHS (translate k r)) := by
  have hd : ContDiff ℝ 2 (translate k r) := hk.comp (contDiff_id.add contDiff_const)
  have hs : HasCompactSupport (translate k r) := hc.comp_homeomorph (Homeomorph.addRight r)
  obtain ⟨hh,he⟩ := hr.formula _ hd hs
  exact he ▸ hh.hasSum

theorem RealWeil.pair_sum (hr : RealWeil) (N : ℕ) (a : Column) (s : ℝ) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    HasSum (dirichletTerm N a s k) (shiftedRHS N a s k) := by
  let terms := fun d e : ℕ => fun ρ : StripZero =>
    amp a d * amp a e * zeroTerm (translate k (Real.log d + s * Real.log e)) ρ
  have ht : HasSum (fun ρ => ∑ d ∈ Icc 1 N, ∑ e ∈ Icc 1 N, terms d e ρ)
      (shiftedRHS N a s k) := by
    unfold shiftedRHS pairTerms
    exact hasSum_sum fun d _ => hasSum_sum fun e _ =>
      (hr.translate_sum hk hc (Real.log d + s * Real.log e)).mul_left (amp a d * amp a e)
  exact ht.congr_fun (pair_identity N a s k)

theorem RealWeil.square_sum (hr : RealWeil) (N : ℕ) (a : Column) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    HasSum (fun ρ : StripZero => zeroTerm k ρ * polynomial N a ρ.val.im ^ 2)
      (shiftedRHS N a 1 k) := by
  apply (hr.pair_sum N a 1 hk hc).congr_fun
  intro ρ
  simp [dirichletTerm,pow_two]

theorem RealWeil.norm_square_sum (hr : RealWeil) (N : ℕ) (a : Column) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) :
    HasSum (fun ρ : StripZero => zeroTerm k ρ * (↑(‖polynomial N a ρ.val.im‖ ^ 2) : ℂ))
      (shiftedRHS N a (-1) k) := by
  apply (hr.pair_sum N a (-1) hk hc).congr_fun
  intro ρ
  simp only [dirichletTerm,neg_one_mul,same_direction,norm_pow]

/-- The comparison is made on the real axis. The right hand side is
a real number via its series representation and the assumed majorant. -/
theorem RealWeil.compare (hr : RealWeil) (N : ℕ) (a : Column) {k m : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    (hm : ContDiff ℝ 2 m) (hd : HasCompactSupport m)
    (hreal : ∀ t : ℝ, transform m t = ((transform m t).re : ℂ))
    (hmajor : ∀ t : ℝ, ‖transform k t‖ ≤ (transform m t).re) :
    ‖shiftedRHS N a 1 k‖ ≤ (shiftedRHS N a (-1) m).re := by
  let v := fun ρ : StripZero => (mult ρ : ℝ) * (transform m ρ.val.im).re
  have h : ∀ ρ : StripZero, ‖zeroTerm k ρ‖ ≤ v ρ := by
    intro ρ
    rw [zeroTerm, norm_mul, norm_natCast]
    exact mul_le_mul_of_nonneg_left (hmajor _) (Nat.cast_nonneg _)
  have hz : HasSum (fun ρ : StripZero => v ρ * ‖polynomial N a ρ.val.im‖ ^ 2)
      (shiftedRHS N a (-1) m).re := by
    apply (Complex.hasSum_re (hr.norm_square_sum N a hm hd)).congr_fun
    intro ρ
    rw [zeroTerm,hreal]
    simp only [v, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hbound := (square_majorization N a k v h hz.summable).2
  rw [(hr.square_sum N a hk hc).tsum_eq, hz.tsum_eq] at hbound
  exact hbound

end PrimeGaps

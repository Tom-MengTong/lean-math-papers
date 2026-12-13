import PrimeGaps07998.Cosine
import Mathlib.Analysis.Real.Pi.Bounds

/-! Derivative estimates on the signed trigonometric polynomial. -/
noncomputable section
namespace PrimeGaps.Quad
open scoped Real

def Bend (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, ∀ x, HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧ |h x| ≤ M

variable {f g : ℝ → ℝ} {M N : ℝ}

theorem Bend.const (a : ℝ) : Bend (fun _ => a) 0 :=
  ⟨fun _ => 0,fun _ => 0,fun x => ⟨hasDerivAt_const x a, hasDerivAt_const x 0, by simp⟩⟩

theorem Bend.add (hf : Bend f M) (hg : Bend g N) :
    Bend (fun x => f x + g x) (M+N) := by
  obtain ⟨f₁,f₂,hf⟩ := hf
  obtain ⟨g₁,g₂,hg⟩ := hg
  exact ⟨fun x => f₁ x + g₁ x,fun x => f₂ x + g₂ x,fun x =>
    ⟨(hf x).1.fun_add (hg x).1,(hf x).2.1.fun_add (hg x).2.1,
      (abs_add_le _ _).trans (add_le_add (hf x).2.2 (hg x).2.2)⟩⟩

theorem Bend.scale (c : ℝ) (hf : Bend f M) :
    Bend (fun x => c * f x) (|c| * M) := by
  obtain ⟨f₁,f₂,hf⟩ := hf
  exact ⟨fun x => c * f₁ x,fun x => c * f₂ x,fun x =>
    ⟨(hf x).1.const_mul c,(hf x).2.1.const_mul c,
      by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf x).2.2 (abs_nonneg _)⟩⟩

theorem Bend.cosine (a : ℝ) : Bend (fun x => Real.cos (a*x)) (a^2) := by
  refine ⟨fun x => -Real.sin (a*x) * a,fun x => -(Real.cos (a*x) * a)*a,fun x => ?_⟩
  have hx : HasDerivAt (fun t : ℝ => a*t) a x := by
    simpa using (hasDerivAt_id' x).const_mul a
  refine ⟨hx.cos,hx.sin.neg.mul_const _,?_⟩
  rw [abs_mul,abs_neg,abs_mul,mul_assoc,← sq, sq_abs]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one _)

end PrimeGaps.Quad

namespace PrimeGaps.Fourier
open Quad
open scoped Real

theorem cosTail_bend (j : ℕ) (l : List ℤ) :
    Bend (cosTail j l) (4 * π^2 * ↑(weightSum j l)) := by
  induction l generalizing j with
  | nil =>
    simp only [weightSum,Nat.cast_zero,mul_zero]
    exact Bend.const 0
  | cons a l ih =>
    have h := ((Bend.cosine (2*π*j)).scale a).add (ih (j+1))
    have he : (fun x => (a:ℝ) * Real.cos (2 * π * j * x) + cosTail (j+1) l x) =
        cosTail j (a::l) := by
      ext x
      rw [cosTail,show 2*π*j*x = 2*π*x*j by ring]
    rw [he] at h
    convert h using 1
    rw [weightSum]
    push_cast
    rw [Nat.cast_natAbs,Int.cast_abs]
    ring

theorem poly_bend (l : List ℤ) :
    Bend (poly l) (8 * π^2 * ↑(weightSum 0 l)) := by
  have h := ((cosTail_bend 0 l).scale 2).add (Bend.const (-(l.headD 0:ℝ)))
  unfold poly
  simp only [sub_eq_add_neg]
  convert h using 1
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

end PrimeGaps.Fourier

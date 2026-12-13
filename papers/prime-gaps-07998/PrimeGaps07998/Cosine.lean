import PrimeGaps07998.Cardinal
import PrimeGaps07998.Period

/-! Real cosine polynomial with the original knot indices and no normalization. -/
noncomputable section
namespace PrimeGaps.Fourier
open MeasureTheory Complex
open scoped Real

def cosTail (j : ℕ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, t => a * Real.cos (2 * π * t * j) + cosTail (j+1) l t

def poly (l : List ℤ) (t : ℝ) : ℝ := 2 * cosTail 0 l t - l.headD 0

@[fun_prop] theorem cosTail_cont (j : ℕ) (l : List ℤ) : Continuous (cosTail j l) := by
  induction l generalizing j with
  | nil => exact continuous_const (y := (0:ℝ))
  | cons a l ih =>
    exact Continuous.add (f := fun t : ℝ => (a:ℝ) * Real.cos (2 * π * t * j))
      (by fun_prop) (ih _)

@[fun_prop] theorem poly_cont (l : List ℤ) : Continuous (poly l) := by
  unfold poly
  fun_prop

theorem cosTail_period (j : ℕ) (l : List ℤ) : Function.Periodic (cosTail j l) 1 := by
  intro t
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    simp only [cosTail,ih,show 2 * π * (t+1) * j = 2 * π * t * j + j * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi]

theorem poly_period (l : List ℤ) : Function.Periodic (poly l) 1 := by
  intro t
  rw [poly,poly,cosTail_period 0 l t]

theorem ft_int {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable (fun x => freq f x * wave t x) := by
  refine Integrable.mono' hf.norm
    ((hf.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul (wave_cont t).aestronglyMeasurable) ?_
  filter_upwards with x
  simp [freq]

theorem ft_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ft (freq (fun x => f x + g x)) t = ft (freq f) t + ft (freq g) t := by
  change (∫ x, (↑(f x + g x) : ℂ) * wave t x) = _
  simp_rw [ofReal_add,add_mul]
  exact integral_add (ft_int hf t) (ft_int hg t)

theorem ft_scale (f : ℝ → ℝ) (a t : ℝ) :
    ft (freq (fun x => a * f x)) t = (a:ℂ) * ft (freq f) t := by
  change (∫ x, (↑(a * f x) : ℂ) * wave t x) = _
  simp_rw [ofReal_mul,mul_assoc]
  exact integral_const_mul _ _

theorem int_tent : Integrable tent := tent_cont.integrable_of_hasCompactSupport tent_compact

theorem int_pair (j : ℕ) : Integrable (fun x => tent (x-j) + tent (x+j)) :=
  (tent_cont.comp (Homeomorph.subRight (j:ℝ)).continuous).integrable_of_hasCompactSupport
    (tent_compact.comp_homeomorph _) |>.add
      ((tent_cont.comp (Homeomorph.addRight (j:ℝ)).continuous).integrable_of_hasCompactSupport
        (tent_compact.comp_homeomorph _))

theorem ft_pair (j : ℕ) (t : ℝ) :
    ft (freq (fun x => tent (x-j) + tent (x+j))) t =
      ft (freq tent) t * (2 * (↑(Real.cos (2*π*t*j)) : ℂ)) := by
  have h1 := (tent_cont.comp (Homeomorph.subRight (j:ℝ)).continuous).integrable_of_hasCompactSupport
    (μ := volume) (tent_compact.comp_homeomorph _)
  have h2 := (tent_cont.comp (Homeomorph.addRight (j:ℝ)).continuous).integrable_of_hasCompactSupport
    (μ := volume) (tent_compact.comp_homeomorph _)
  rw [ft_add (f := fun x => tent (x-j)) (g := fun x => tent (x+j)) h1 h2]
  have hm : freq (fun x => tent (x-j)) = translate (freq tent) (-(j:ℝ)) := by
    funext x
    simp [freq,translate,sub_eq_add_neg]
  have hp : freq (fun x => tent (x+j)) = translate (freq tent) j := rfl
  unfold ft
  rw [hm,hp,transform_translate,transform_translate,ofReal_cos]
  let z : ℂ := ↑(2 * π * t * j)
  rw [show -I * (↑(2 * π * t) : ℂ) * ↑(-(j:ℝ)) = z * I by unfold z; push_cast; ring,
    show -I * (↑(2 * π * t) : ℂ) * ↑(j:ℝ) = -(z * I) by unfold z; push_cast; ring]
  rw [Complex.cos]
  unfold z
  ring_nf

theorem ft_symm (j : ℕ) (l : List ℤ) (t : ℝ) :
    ft (freq (symmetric j l)) t = ft (freq tent) t * (2 * (↑(cosTail j l t) : ℂ)) := by
  induction l generalizing j with
  | nil =>
    rw [symmetric_nil]
    simp [freq,ft,transform,cosTail]
  | cons a l ih =>
    have hi := (symmetric_cont (j+1) l).integrable_of_hasCompactSupport
      (μ := volume) (symmetric_compact _ _)
    rw [show symmetric j (a::l) = _ from funext (symmetric_cons j a l),
      ft_add ((int_pair j).const_mul (a:ℝ)) hi,ft_scale,ft_pair,ih,cosTail,
      ofReal_add,ofReal_mul]
    ring

def evenSpline (l : List ℤ) (x : ℝ) := spline l |x|

theorem ft_evenSpline (l : List ℤ) (t : ℝ) :
    ft (freq (evenSpline l)) t = ft (freq tent) t * ↑(poly l t) := by
  have h : evenSpline l = fun x => symmetric 0 l x + (-(l.headD 0:ℝ)) * tent x := by
    funext x
    rw [evenSpline,spline_symm,neg_mul,sub_eq_add_neg]
  have hi := (symmetric_cont 0 l).integrable_of_hasCompactSupport
    (μ := volume) (symmetric_compact _ _)
  rw [h,ft_add hi (int_tent.const_mul _),ft_scale,ft_symm,poly]
  push_cast
  ring

end PrimeGaps.Fourier

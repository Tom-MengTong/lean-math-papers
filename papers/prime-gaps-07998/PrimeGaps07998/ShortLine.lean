import PrimeGaps07998.Transverse

/-!
# The phase on a short lattice line

On a piece of fixed determinant sign, d is the positive signed determinant.
Use the two actual affine denominators everywhere, even for the derivative.
-/
noncomputable section
namespace PrimeGaps.Lines
open Set Filter
open scoped Topology

structure Aff where
  offset : ℝ
  step : ℝ

namespace Aff

def eval (s : Aff) (x : ℝ) := s.offset + s.step*x
def rate (s : Aff) (T x : ℝ) := T * s.step / s.eval x

@[fun_prop] theorem continuous (s : Aff) : Continuous s.eval := by
  unfold eval
  fun_prop

theorem slope (s : Aff) (x : ℝ) : HasDerivAt s.eval s.step x := by
  have h := (((hasDerivAt_id' x).const_mul s.step).const_add s.offset)
  rw [mul_one] at h
  exact h

theorem rate_deriv (s : Aff) {T x : ℝ} (_ht : 0 < T) (hs : 0 < s.eval x) :
    HasDerivAt (s.rate T) (-(s.rate T x)^2/T) x := by
  unfold rate
  convert (hasDerivAt_const x (T * s.step)).fun_div (s.slope x) hs.ne' using 1
  field_simp
  ring

end Aff

structure Line where
  m : Aff
  m' : Aff
  d : Aff
  C : ℝ

namespace Line

def regularAt (s : Line) (x : ℝ) :=
  0 < s.m.eval x ∧ 0 < s.m'.eval x ∧ 0 < s.d.eval x

def ratio (s : Line) (x : ℝ) := s.d.eval x / (s.m.eval x * s.m'.eval x)
def phase (s : Line) (x : ℝ) := s.C * Real.sqrt (s.ratio x)

def first (s : Line) (T x : ℝ) :=
  p1 (s.m.rate T x) (s.m'.rate T x) (s.d.rate T x)
def second (s : Line) (T x : ℝ) :=
  q1 (s.m.rate T x) (s.m'.rate T x) (s.d.rate T x)
def third (s : Line) (T x : ℝ) :=
  r1 (s.m.rate T x) (s.m'.rate T x) (s.d.rate T x)
def coeff (s : Line) (T x : ℝ) :=
  P (s.m.rate T x) (s.m'.rate T x) (s.d.rate T x)

variable {s : Line} {x T : ℝ}

theorem regularAt.near (hs : s.regularAt x) : ∀ᶠ y in 𝓝 x, s.regularAt y :=
  (s.m.continuous.continuousAt.eventually (lt_mem_nhds hs.1)).and
    ((s.m'.continuous.continuousAt.eventually (lt_mem_nhds hs.2.1)).and
      (s.d.continuous.continuousAt.eventually (lt_mem_nhds hs.2.2)))

theorem regularAt.flow (hs : s.regularAt x) (ht : 0 < T) :
    Flow T (s.m.rate T) (s.m'.rate T) (s.d.rate T) x :=
  ⟨s.m.rate_deriv ht hs.1, s.m'.rate_deriv ht hs.2.1, s.d.rate_deriv ht hs.2.2⟩

theorem regularAt.ratio_pos (hs : s.regularAt x) : 0 < s.ratio x :=
  div_pos hs.2.2 (mul_pos hs.1 hs.2.1)

theorem regularAt.dratio (hs : s.regularAt x) (ht : 0 < T) :
    HasDerivAt s.ratio (2 * s.first T x * s.ratio x / T) x := by
  obtain ⟨hm,hm',hd⟩ := hs
  unfold ratio first p1 Aff.rate
  convert (s.d.slope x).fun_div ((s.m.slope x).fun_mul (s.m'.slope x))
    (mul_pos hm hm').ne' using 1
  field_simp
  ring

theorem regularAt.dphase (hs : s.regularAt x) (ht : 0 < T) :
    HasDerivAt s.phase (s.phase x * s.first T x / T) x := by
  have hq := hs.ratio_pos
  have hz := Real.sqrt_pos.mpr hq
  unfold phase
  convert ((hs.dratio ht).sqrt hq.ne').const_mul s.C using 1
  field_simp
  rw [Real.sq_sqrt hq.le]
  ring

theorem regularAt.dtwo (hs : s.regularAt x) (ht : 0 < T) :
    HasDerivAt (deriv s.phase) (s.phase x * ((s.first T x)^2 + s.second T x) / T^2) x := by
  have hf : HasDerivAt (s.first T) (s.second T x / T) x := (hs.flow ht).first
  have H := (((hs.dphase ht).fun_mul hf).div_const T)
  have he : deriv s.phase =ᶠ[𝓝 x] fun y => s.phase y * s.first T y / T :=
    hs.near.mono fun _ h => (h.dphase ht).deriv
  convert H.congr_of_eventuallyEq he using 1
  ring

theorem regularAt.dthree (hs : s.regularAt x) (ht : 0 < T) :
    HasDerivAt (deriv (deriv s.phase)) (s.phase x * s.coeff T x / T^3) x := by
  have hf : HasDerivAt (s.first T) (s.second T x / T) x := (hs.flow ht).first
  have hg : HasDerivAt (s.second T) (s.third T x / T) x := (hs.flow ht).second
  have H := ((hs.dphase ht).fun_mul ((hf.fun_pow 2).fun_add hg)).div_const (T^2)
  have he : deriv (deriv s.phase) =ᶠ[𝓝 x]
      (fun y => s.phase y * ((s.first T y)^2 + s.second T y) / T^2) :=
    hs.near.mono fun _ h => (h.dtwo ht).deriv
  convert H.congr_of_eventuallyEq he using 1
  rw [show s.coeff T x = (s.first T x)^3 + 3 * s.first T x * s.second T x +
    s.third T x by rfl]
  norm_num
  ring

theorem regularAt.normalization (hs : s.regularAt x) (ht : 0 < T) (hk : 0 < s.C) :
    T^3 * iteratedDeriv 3 s.phase x / s.phase x = s.coeff T x := by
  have hp : 0 < s.phase x := mul_pos hk (Real.sqrt_pos.mpr hs.ratio_pos)
  have he : iteratedDeriv 3 s.phase x = s.phase x * s.coeff T x / T^3 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hs.dthree ht).deriv
  rw [he]
  field_simp

end Line
end PrimeGaps.Lines

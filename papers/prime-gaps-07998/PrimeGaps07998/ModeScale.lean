import PrimeGaps07998.StripLaw

/-! Mode scales shared by one whole determinant strip. The actual
fraction X·D₀/(mm') need not be monotone on a long lattice line. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Strips
open Real Saddle

structure Zone (U Q H : ℝ) : Prop where
  u : 32 ≤ U
  eq : U^6 = Q
  h : 1 ≤ H
  small : 1000*H ≤ U^2

structure Level (Q H Y D N : ℝ) : Prop where
  lo : Q^2/128 ≤ Y*(D/(N*N))
  hi : Y*(D/(N*N)) ≤ H*Q^2/2

variable {U Q H Y D N : ℝ} {l : ℕ}

namespace Zone
variable (h : Zone U Q H)
include h

theorem up : 0 < U := by linarith [h.u]
theorem hp : 0 < H := by linarith [h.h]
theorem scale : Scale (U^2) Q := ⟨by linarith [h.small,h.h],by rw [← pow_mul];exact h.eq⟩
theorem qp : 0 < Q := h.scale.qp
theorem sqrtQ : √Q = U^3 := by
  rw [← h.eq,show U^6 = (U^3)^2 by ring,sqrt_sq (by have := h.up;positivity)]
theorem gauss (hl : l ∈ spectrum H) :
    ‖Saddle.gauss (U^2) Q l‖ ≤ 60*U^3 := by
  obtain ⟨h₁,h₂⟩ := spectrum_limits hl
  rw [← h.sqrtQ]
  exact h.scale.gauss_bound h₁ (by linarith [h.small,h.h])

theorem mode_scale (hy : 0 < Y) (hd : 0 < D) (hn : 0 < N) (g : Level Q H Y D N)
    (hl : l ∈ spectrum H) :
    ∃ S : ℝ, 1 ≤ S ∧ U/2 ≤ S ∧ S ≤ 2*H*U ∧
      2*√(l*Y)*√(D/(N*N)) = S^6 := by
  obtain ⟨h₁,h₂⟩ := spectrum_limits hl
  have hh := h.hp
  have hu := h.up
  have hq := h.qp
  let R := 2*√(l*Y)*√(D/(N*N))
  have hr : 0 < R := by
    have : 0 < (l:ℝ) := by linarith
    unfold R;positivity
  have he : R^2 = 4*l*(Y*(D/(N*N))) := by
    unfold R
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)];ring
  have hmin : Q/8 ≤ R := by
    have ht : Q^2/128 ≤ (l:ℝ)*(Y*(D/(N*N))) := g.lo.trans
      (le_mul_of_one_le_left (by positivity) h₁)
    apply (sq_le_sq₀ (by positivity) hr.le).mp
    linarith only [ht,he,sq_nonneg Q]
  have hmax : R ≤ 4*H*Q := by
    have ht := mul_le_mul h₂ g.hi (by positivity) (by positivity)
    apply (sq_le_sq₀ hr.le (by positivity)).mp
    linarith only [ht,he,sq_nonneg (H*Q)]
  let S := exp (log R/6)
  have hs : 0 < S := exp_pos _
  have hs' : S^6 = R := by
    unfold S;rw [← exp_nat_mul,show ↑(6:ℕ)*(log R/6)=log R by push_cast;ring,exp_log hr]
  have hs₀ : U/2 ≤ S := by
    by_contra! ht
    have hh' := pow_lt_pow_left₀ ht hs.le (by decide : (6:ℕ)≠0)
    linarith only [hh',h.eq,hs',hmin,hq]
  have hs₁ : S ≤ 2*H*U := by
    by_contra! ht
    have hh' := pow_lt_pow_left₀ ht (by positivity) (by decide : (6:ℕ)≠0)
    rw [mul_pow,mul_pow,h.eq,hs'] at hh'
    have h6 : H ≤ H^6 := by simpa using pow_le_pow_right₀ h.h (by decide : 1 ≤ (6:ℕ))
    linarith only [hh',hmax,mul_le_mul_of_nonneg_right h6 hq.le,show 0 < H*Q by positivity]
  exact ⟨S,by linarith [h.u],hs₀,hs₁,hs'.symm⟩
end Zone
end PrimeGaps.Strips

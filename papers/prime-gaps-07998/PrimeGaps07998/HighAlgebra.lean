import PrimeGaps07998.HighTower
import PrimeGaps07998.HighMonomials

/-! Audit the normalization and remove the moving slope width. The zero strip is charged once. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Free
open Real Grouping Strips

variable {D K Q N R H U V t C L E : ℝ}

def cleaned (C U Q H V N K R t : ℝ) :=
  432 * (Q^2*N/(K*t)) * (1+log (2*K)) +
    28800000 * (Q*R*N/(K*t)) * (1+log R) +
    768 * (Strips.price C H U V*Q*N^2)

theorem clean (hk : 0 < K) (hn : 0 < N) (ht : 0 < t) (ht' : t ≤ 1) (hq : 0 < Q)
    (hb : 0 ≤ bill C U Q H V N K R (4*t*K*N)) (D : ℝ) :
    (2*Q*D^2)*(2*width (N/(K*t)) K N*bill C U Q H V N K R (4*t*K*N)) ≤
      K^2*D^2*cleaned C U Q H V N K R t := by
  have hw : width (N/(K*t)) K N ≤ 3/t := by
    unfold width
    rw [show 2*K*(N/(K*t))/N=2/t by field_simp,← le_sub_iff_add_le,
      ← sub_div,le_div_iff₀ ht]
    linarith
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hb)
    (by positivity)).trans_eq ?_
  unfold bill cleaned
  field_simp
  ring

theorem clean_total (hL : 1 ≤ L) (hc : 0 < C) (he : 0 < E)
    (hz : Q^2*N/(K*t) = E) (hn : Q*R*N/(K*t) ≤ E)
    (hp : Strips.price C H U V*Q*N^2 ≤ 8704000000000*(1+C)*E)
    (hk : 1+log (2*K) ≤ 3*L) (hr : 1+log R ≤ 2*L) (ho : 1 ≤ R) :
    cleaned C U Q H V N K R t ≤ (100000000*(1+C)*L)^2*E := by
  have h₀ : 0 ≤ 1+log R := by linarith [log_nonneg ho]
  have h₁ : E*L ≤ (1+C)*L*E := by nlinarith only [mul_nonneg hc.le (mul_nonneg he.le
    (zero_le_one.trans hL))]
  have h₂ : (1+C)*E ≤ (1+C)*L*E :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL) he.le
  have h₃ : (1+C)*L*E ≤ ((1+C)*L)^2*E := by
    apply mul_le_mul_of_nonneg_right _ he.le
    exact le_self_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) hL) (by norm_num)
  unfold cleaned
  rw [hz]
  have hb := mul_le_mul hn hr h₀ he.le
  have hl' := mul_le_mul_of_nonneg_left hk he.le
  linarith only [hp,hb,hl',h₁,h₂,h₃,show 0 ≤ (1+C)*L*E by have := zero_le_one.trans hL;positivity]

end PrimeGaps.Free

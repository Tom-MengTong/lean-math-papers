import PrimeGaps07998.ThirdTest

/-!
Write G = S^6, T = B S^2 and ℓ comparable with p^4.  The gain per
level p is proportional to p itself, so the series sums geometrically.
All constants below are uniform in B, S and in the integer endpoints.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Osc
open Real

def budget (B S : ℝ) := √B * S^2 + B*S

variable {B S C p L H : ℝ}

theorem budget_sq (hb : 0 ≤ B) (hs : 0 ≤ S) :
    B*S^4 ≤ (budget B S)^2 ∧ (B*S)^2 ≤ (budget B S)^2 := by
  have h : B*S^4 = (√B * S^2)^2 := by rw [mul_pow,sq_sqrt hb]; ring
  rw [h]
  unfold budget
  constructor <;> gcongr <;> simp <;> positivity

theorem lower_root (hb : 0 < B) (hc : 0 < C) (hp : 0 < p) (hh : B/2 ≤ H) :
    p^2/(2*C*B) ≤ √(p^4/(C^2*B^3)*H) := by
  apply Real.le_sqrt_of_sq_le
  field_simp
  linarith

theorem inner_cost (hb : 0 < B) (hc : 0 < C) (hp : 0 < p) (hl : 0 ≤ L)
    (hh : B/2 ≤ H) (hu : H ≤ B) :
    L/H + 40*(C^2*p^4/B^3*H*L+2)/√(p^4/(C^2*B^3)*H) ≤
      2*L/B + 80*C^3*p^2*L/B + 160*C*B/p^2 := by
  calc
    _ ≤ L/(B/2) + 40*(C^2*p^4/B^3*B*L+2)/(p^2/(2*C*B)) := by
      have hr := lower_root hb hc hp hh
      gcongr
    _ = _ := by field_simp; ring

theorem simple_cost (hb : 0 < B) (hc : 1 ≤ C) (hp : 0 < p) (hpp : p ≤ 1) (hl : 0 ≤ L)
    (hh : B/2 ≤ H) (hu : H ≤ B) :
    L/H + 40*(C^2*p^4/B^3*H*L+2)/√(p^4/(C^2*B^3)*H) ≤
      82*C^3*L/B + 160*C*B/p^2 := by
  have hc' : 0 < C := by linarith
  have hc3 := one_le_pow₀ hc (n:=3)
  refine (inner_cost hb hc' hp hl hh hu).trans (add_le_add_left ?_ _)
  calc
    _ ≤ 2*C^3*L/B + 80*C^3*1^2*L/B := by
      have h' : 2 ≤ 2*C^3 := by linarith
      gcongr
    _ = _ := by ring

theorem outer_cost (hb : 0 < B) (hs : 0 < S) (hc : 1 ≤ C)
    (hp : 0 < p) (hpp : p ≤ 1) (hps : 1 ≤ p^4*S^2) (hl : 0 ≤ L)
    (hlen : L ≤ C*p^4*(B*S^2)) (hh : B/2 ≤ H) (hu : H ≤ B) :
    (L+H)*(L/H + 40*(C^2*p^4/B^3*H*L+2)/√(p^4/(C^2*B^3)*H)) ≤
      (32*C^3*p*budget B S)^2 := by
  have hc' : 0 < C := by linarith
  have hh' : 0 < H := by linarith
  have h1 : L+H ≤ 2*(C*p^4*(B*S^2)) := by
    have hs' : 1 ≤ C*(p^4*S^2) := one_le_mul_of_one_le_of_one_le hc hps
    linarith only [hu,hlen,mul_le_mul_of_nonneg_left hs' hb.le]
  have h2 := simple_cost hb hc hp hpp hl hh hu
  have h3 : B*S^4 ≤ (budget B S)^2 := (budget_sq hb.le hs.le).1
  have h4 : (B*S)^2 ≤ (budget B S)^2 := (budget_sq hb.le hs.le).2
  calc
    _ ≤ (2*(C*p^4*(B*S^2))) * (82*C^3*(C*p^4*(B*S^2))/B + 160*C*B/p^2) := by
      refine mul_le_mul h1 (h2.trans ?_) (by positivity) (by positivity)
      gcongr
    _ = 164*C^5*p^8*(B*S^4) + 320*C^2*p^2*(B*S)^2 := by field_simp; ring
    _ ≤ 164*C^6*p^2*(budget B S)^2 + 320*C^6*p^2*(budget B S)^2 := by
      have e1 : C^5 ≤ C^6 := pow_le_pow_right₀ hc (by decide)
      have e2 : C^2 ≤ C^6 := pow_le_pow_right₀ hc (by decide)
      have e3 : p^8 ≤ p^2 := pow_le_pow_of_le_one hp.le hpp (by decide)
      gcongr
    _ ≤ _ := by
      rw [show (32*C^3*p*budget B S)^2 = 1024*C^6*p^2*(budget B S)^2 by ring]
      linarith only [show 0 ≤ C^6*p^2*(budget B S)^2 by positivity]

end PrimeGaps.Osc

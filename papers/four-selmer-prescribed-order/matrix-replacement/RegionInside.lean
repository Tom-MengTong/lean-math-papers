import RegionBox
open Finset Real FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
variable {X F : ℝ} {h j A U : ℕ} {d : Local A U}

namespace Range
variable (r : Range X F h j)
include r

lemma inner {H : ℝ} (hh : 1 ≤ H) (ha : (A:ℝ) ≤ H^2) (hu : (U:ℝ) ≤ F*X)
    {x : ℤ} (hx : x^2 < 2*(A:ℤ)*U) :
    -(rad X F H : ℤ) < x ∧ x < rad X F H := by
  have hf := r.hf
  have hn := r.hx
  have hb : (x:ℝ)^2 < 2*(A:ℝ)*U := by exact_mod_cast hx
  have hsq : (x:ℝ)^2 < (rad X F H:ℝ)^2 := by
    calc
      _ < 2*(A:ℝ)*U := hb
      _ ≤ 2*H^2*(F*X) := by gcongr
      _ = 2*(F*H^2*X) := by ring
      _ ≤ 4*F*(F*H^2*X) := by gcongr; linarith
      _ = (2*F*H*√X)^2 := by rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hn)]; ring
      _ ≤ (rad X F H:ℝ)^2 := pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hb : x^2 < (rad X F H : ℤ)^2 := by exact_mod_cast hsq
  rw [←sq_abs x] at hb
  exact abs_lt.mp (lt_of_pow_lt_pow_left₀ 2 (Int.natCast_nonneg _) hb)

lemma point (a : Primitive d) (ha : (A:ℝ) ≤ cap h 160) (hu : (U:ℝ) ≤ F*X) :
    (-(wide X F h:ℤ)<a.x ∧ a.x<wide X F h) ∧
    (-(narrow X F:ℤ)<a.y ∧ a.y<narrow X F) := by
  constructor
  · exact r.inner (cap_ge_one _ (by norm_num)) (by rw [cap_pow]; norm_num; exact ha)
      hu a.xb
  · exact r.inner (A:=1) le_rfl (by norm_num) hu (by simpa using a.yb)

lemma inside (a : Primitive d) (ha : (A:ℝ) ≤ cap h 160) (hu : (U:ℝ) ≤ F*X) :
    ((region X F h).Y A).inside (a.x,a.y) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := r.point a ha hu
  simp only [Box.inside,Rect.Y,region,Nat.cast_mul,Nat.cast_ofNat]
  omega

lemma square (a : Primitive d) (ha : (A:ℝ) ≤ cap h 160) (hu : (U:ℝ) ≤ F*X) :
    (a.x,a.y) ∈ Quad.interval (wide X F h) ×ˢ Quad.interval (wide X F h) := by
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := r.point a ha hu
  have hm := r.larger
  simp only [Quad.interval,mem_product,mem_Icc]
  omega

lemma validY (A : ℤ) : ((region X F h).Y A).Valid X h F :=
  Rect.y_valid _ _ ((one_le_sqrt.mpr r.hx).trans r.fs) r.fits.1 r.fits.2

lemma div_le {u : ℕ} (hu : u^2 ≤ U) (hs : (U:ℝ) ≤ F*X) :
    (u:ℝ) ≤ F*√X ∧ u ≤ 2^j := by
  have h0 : (u:ℝ)^2 ≤ F*X := le_trans (by exact_mod_cast hu : (u:ℝ)^2 ≤ U) hs
  have hf := r.hf
  have hx := r.hx
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (zero_le_one.trans hx)]
    exact h0.trans (mul_le_mul_of_nonneg_right (by nlinarith) (zero_le_one.trans hx))
  · have hn := h0.trans (mul_le_mul_of_nonneg_right r.small (zero_le_one.trans hx))
    have hv : (u:ℝ) ≤ X := le_of_sq_le_sq (hn.trans_eq (sq X).symm) (zero_le_one.trans hx)
    exact Nat.cast_le.mp (hv.trans r.cover)

#print axioms point
#print axioms div_le
end Range
end
end FourSelmer.NormGrid

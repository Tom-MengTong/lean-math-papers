import CylinderTiles

/-! Count a section of the integer grid at mesh 10^-6. All rounding
estimates hold even when A or U is small. -/
namespace FourSelmer.Short
open Finset
variable {A U : ℕ}

def mesh : ℕ := 1000000
def step (n : ℕ) := Nat.sqrt (mesh*n)
def width (n : ℕ) := Nat.sqrt (n-1)+1
lemma step_upper (n : ℕ) : (step n)^2 ≤ 1000000*n := Nat.sqrt_le' _
lemma step_lower {n : ℕ} (hn : 0 < n) : 998001*n ≤ (step n)^2 := by
  have h1 : 999 ≤ step n := Nat.le_sqrt'.mpr (by unfold mesh; omega)
  have h2 : 1000000*n < (step n+1)^2 := Nat.lt_succ_sqrt' _
  have h3 : 999 * (step n+1) ≤ 1000 * step n := by omega
  have h4 := Nat.pow_le_pow_left h3 2
  rw [mul_pow,mul_pow 1000] at h4
  have h5 := Nat.mul_le_mul_left (999^2) h2.le
  norm_num at h4 h5
  omega

lemma width_lower (n : ℕ) : n ≤ (width n)^2 := by
  have h : n - 1 < (width n)^2 := Nat.lt_succ_sqrt' _
  omega

lemma width_small {n : ℕ} (hn : 0 < n) (i j : ℤ)
    (hi : i ∈ Ico 0 (width n:ℤ)) (hj : j ∈ Ico 0 (width n:ℤ)) :
    (i-j)^2 < (n:ℤ) := by
  have hsq : (((n-1).sqrt:ℤ))^2 ≤ ((n-1:ℕ):ℤ) := by exact_mod_cast Nat.sqrt_le' (n-1)
  rw [← sq_abs (i-j)]
  have h : |i-j| ≤ ((n-1).sqrt:ℤ) := by
    simp only [width,mem_Ico,Nat.cast_add,Nat.cast_one] at hi hj
    rw [abs_le]
    omega
  exact lt_of_le_of_lt ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans hsq) (by omega)

theorem enough (ha : 0 < A) (hu : 0 < U) :
    2*A*U*mesh*mesh < width (2*A*U)*(4*360705*step U*step A) := by
  have hs := Nat.mul_le_mul (width_lower (2*A*U)) (Nat.mul_le_mul (step_lower hu) (step_lower ha))
  rw [← Nat.pow_lt_pow_iff_left (n:=2) (by decide)]
  calc
    _ < (4*360705)^2 * (2*A*U*((998001*U)*(998001*A))) := by
      unfold mesh
      ring_nf
      gcongr; norm_num
    _ ≤ (4*360705)^2 * ((width (2*A*U))^2*((step U)^2*(step A)^2)) :=
      Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem section_points (ha : 0 < A) (hu : 0 < U) :
    ∃ s : Finset (ℤ × ℤ), 2*A*U*mesh*mesh < width (2*A*U) * s.card ∧
    ∀ v ∈ s, 2*((A:ℤ)*v.1^2+(U:ℤ)*v.2^2) < (mesh:ℤ)^2*A*U := by
  obtain ⟨s,hs,h⟩ := staircase ha hu (step_upper U) (step_upper A)
  exact ⟨s,by rw [hs]; exact enough ha hu,fun v hv => (h v hv).2⟩

#print axioms section_points
end FourSelmer.Short

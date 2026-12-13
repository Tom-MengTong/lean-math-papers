import PrimeGaps07998.RosserBounds

/-! A dimension-one upper sieve on the exact finite Euler-product scale.
No asymptotic sieve or distribution hypothesis is used for the main term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace PrimeGaps.Rosser
open Height Finset Real Envelope
variable {n : ℕ} {X L : ℝ}

def Bounds (X : ℝ) (n : ℕ) :=
  X/Height.v * (mass true X n density - V n) ≤ A (mesh X n) ∧
  (2 ≤ mesh X n → X/Height.v * (V n - mass false X n density) ≤ B (mesh X n))

theorem increment (hp : (n+1).Prime) :
    V (n+1) = V n - density (n+1)*V n := by rw [V_add hp]; ring

theorem upper_next (hp : (n+1).Prime) (hx : 0 < X) (ih : ∀ Y, 0 < Y → Bounds Y n) :
    X/Height.v * (mass true X (n+1) density - V (n+1)) ≤ A (mesh X (n+1)) := by
  have h₁ := (ih X hx).1
  have h₂ := A_step (mesh_pos (n+1) hx).le (mesh_down hp hx)
  rw [mass_add hp,increment hp]
  simp only [true_and,Bool.not_true,skip_iff]
  unfold U at h₂
  by_cases hs : mesh X n < Envelope.cutoff
  · rw [ite_eq_left hs] at h₂ ⊢
    have ht : mesh X n-mesh X (n+1) = X/Height.v*density (n+1)*V n := by
      rw [mesh_add hp,mesh]; ring
    rw [ht] at h₂
    linarith only [h₁,h₂]
  · rw [ite_eq_right hs] at h₂ ⊢
    have he : 3 ≤ mesh X n := by unfold Envelope.cutoff at hs;linarith
    have hv : 1 < mesh X n := by linarith
    have hc := (ih _ (child_pos hv)).2 (by rw [mesh_child]; linarith)
    rw [mesh_child] at hc
    have h₃ := (transfer hp hx hv hc).trans h₂
    linarith only [h₁,h₃]

theorem lower_next (hp : (n+1).Prime) (hx : 0 < X) (ih : ∀ Y, 0 < Y → Bounds Y n)
    (hs : 2 ≤ mesh X (n+1)) :
    X/Height.v * (V (n+1) - mass false X (n+1) density) ≤ B (mesh X (n+1)) := by
  have he := hs.trans (mesh_down hp hx)
  have hv : 1 < mesh X n := by linarith
  have h₁ := (ih X hx).2 he
  have h₂ := B_step hs (mesh_down hp hx)
  have hc := (ih _ (child_pos hv)).1
  rw [mesh_child] at hc
  have h₃ := (transfer hp hx hv hc).trans h₂
  rw [mass_add hp,increment hp]
  simp only [Bool.false_eq_true,false_and,ite_false,Bool.not_false]
  linarith only [h₁,h₃]

theorem bounds (n : ℕ) (hx : 0 < X) : Bounds X n := by
  induction n generalizing X with
  | zero =>
    have he : V 0 = 1 := by simp [V,Radical.Z_prod,small]
    unfold Bounds
    rw [mass_zero,mass_zero,he,sub_self,mul_zero]
    exact ⟨A_nn _,fun _ => B_nn _⟩
  | succ n ih =>
    by_cases hp : (n+1).Prime
    · exact ⟨upper_next hp hx @ih,lower_next hp hx @ih⟩
    · simpa only [Bounds,mesh,V,mass,small_skip hp] using ih hx

theorem upper_density (hx : 0 < X) (hs : mesh X n ≤ 3) :
    mass true X n density * X ≤ (361/100:ℝ)*(9/16) := by
  have hu := (bounds n hx).1.trans (A_small hs)
  unfold mesh Height.v C at hu
  linarith only [hu]

def scale (L : ℝ) := 621/500*L

theorem mesh_floor (hl : threshold ≤ L) : mesh (scale L) ⌊exp L⌋₊ ≤ 3 := by
  have hl' : L < log (↑⌊exp L⌋₊+1:ℝ) :=
    lt_log_iff_exp_lt (by positivity) |>.mpr (Nat.lt_floor_add_one (exp L))
  have h := (mul_le_mul_of_nonneg_left hl'.le (V_pos _).le).trans
    (mertens_upper (hl.trans hl'.le))
  unfold mesh scale Height.v
  linarith only [h]

theorem terminal (hl : threshold ≤ L) :
    mass true (scale L) ⌊exp L⌋₊ density ≤ (18/11)/L := by
  have hh : 0 < L := lt_of_lt_of_le (by norm_num : (0:ℝ)<40) ((le_max_left _ _).trans hl)
  have hu := upper_density (by unfold scale;positivity) (mesh_floor hl)
  rw [le_div_iff₀ hh]
  unfold scale at hu ⊢
  linarith only [hu]

end PrimeGaps.Rosser

import PrimeGaps07998.DoubleForm
import PrimeGaps07998.Scaling

/-! A weak form of ARITHMETIC (1) suffices. We ask for an arbitrary
fixed multiple of M, with uniformity on [M²/2,2M²] and length at most M.
The statement has no Fourier test, and no error for unit × unit. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Sharp
open Finset Filter
open scoped ArithmeticFunction

def primitive (y : ℝ) (r : ℕ) :=
  y/r - ∑ v ∈ Icc 1 ⌊y/r⌋₊, Λ v

def interval (y z : ℝ) (r : ℕ) := primitive z r - primitive y r

def ShortPairs : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop,
    ∀ y z : ℝ, M^2/2 ≤ y → y ≤ z → z ≤ 2*M^2 → z-y ≤ M →
    ∀ f g : Column, Atom (Real.log M) f → (Atom (Real.log M) g ∨ g = unitCol) →
      |form (cutoff (Real.log M) β) (interval y z) f g| ≤ ε * M

theorem interval_sub (N : ℕ) (f : Column) (y z : ℝ) :
    remove N f (interval y z) = remove N f (primitive z) - remove N f (primitive y) := by
  simp only [remove,form,interval,mul_sub,sum_sub_distrib]
  ring

theorem concatenate {M C : ℝ} (hm : 0 < M) (F : ℝ → ℝ)
    (h : ∀ y z, M^2/2 ≤ y → y ≤ z → z ≤ 2*M^2 → z-y ≤ M → |F z - F y| ≤ C)
    (n : ℕ) {y z : ℝ} (hy : M^2/2 ≤ y) (hz : z ≤ 2*M^2) (hle : y ≤ z)
    (hd : z-y ≤ n*M) : |F z - F y| ≤ n*C := by
  induction n generalizing y with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hd
    rw [show z = y by linarith,sub_self,abs_zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    let b := min z (y+M)
    have hb : y ≤ b := le_min hle (le_add_of_nonneg_right hm.le)
    have hb' : b ≤ z := min_le_left _ _
    have h1 := h y b hy hb (hb'.trans hz) (by linarith [show b ≤ y+M from min_le_right _ _])
    have h2 : z-b ≤ n*M := by
      rw [Nat.cast_succ] at hd
      unfold b
      rcases min_choice z (y+M) with h|h
      · rw [h,sub_self]; positivity
      · rw [h]; linarith
    have h3 := ih (hy.trans hb) hb' h2
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (F b) _).trans (add_le_add h3 h1)

theorem extended_interval (hs : ShortPairs) {J : ℕ} (hj : 0 < J) {A ε : ℝ}
    (ha : 0 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ y z : ℝ, x/2 ≤ y → y ≤ z → z ≤ 2*x →
      z-y ≤ A * logM x * Real.sqrt x →
      |remove (cutoff (logM x) β) (columnsAt (logM x) J).total (interval y z)| ≤
        ε * logM x * Real.sqrt x := by
  let η := ε / ((A+1)*(Loss J+1))
  have hL := loss_nn J
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [eventually_gt_atTop 0, logM_atTop.eventually (eventually_ge_atTop 1),
    Real.tendsto_sqrt_atTop.eventually (hs η hη)] with x hx hl hshort y z hy hyz hz hd
  let f := (columnsAt (logM x) J).total
  let N := cutoff (logM x) β
  let M := Real.sqrt x
  let n := ⌈A * logM x⌉₊
  have hm : 0 < M := Real.sqrt_pos.mpr hx
  have h2 : M^2 = x := Real.sq_sqrt hx.le
  have hu (u v : ℝ) (hu : M^2/2 ≤ u) (hv : u ≤ v) (hv' : v ≤ 2*M^2)
      (hh : v-u ≤ M) :
      |remove N f (primitive v) - remove N f (primitive u)| ≤ Loss J * (η*M) := by
    rw [← interval_sub]
    exact extend (zero_lt_one.trans_le hl) hj (mul_pos hη hm).le _ (hshort u v hu hv hv' hh)
  rw [interval_sub]
  have hstep := concatenate hm (fun v => remove N f (primitive v)) hu n (y := y) (z := z)
    (by rwa [h2]) (by rwa [h2]) hyz
    (hd.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hm.le))
  have hn : (n:ℝ) ≤ (A+1)*logM x := by
    exact (Nat.ceil_lt_add_one (show 0 ≤ A*logM x from mul_nonneg ha.le
      (zero_le_one.trans hl))).le.trans (by linarith)
  refine hstep.trans ?_
  calc
    _ ≤ (A+1)*logM x * ((Loss J+1)*(η*M)) := by gcongr; linarith
    _ = _ := by
      change _ = ε * logM x * M
      unfold η
      field_simp

end PrimeGaps.Sharp

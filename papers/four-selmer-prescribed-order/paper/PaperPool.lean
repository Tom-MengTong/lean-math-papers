import DyadicBudget
import SmallDivisors

/-! Explicit threshold checks for a fixed union of reduced residue classes.
The only lower bound needed on the pool is exp(80h) ≤ K h N for fixed K. -/

open Finset Real Filter
namespace FourSelmer
noncomputable section

def window {M : ℕ} (A : Finset (ZMod M)) (h : ℕ) := primePool A (cutoff h) (cutoff h/2)

/-- In particular any allowed fixed class modulo 8 times an odd integer
whose image modulo 4 is 1 is permitted. -/
structure Allowed {M : ℕ} (A : Finset (ZMod M)) : Prop where
  units : ∀ a ∈ A, IsUnit a
  mod4 : ∀ p : ℕ, (p : ZMod M) ∈ A → p % 4 = 1

theorem allowed_of_reduction {M : ℕ} (d : 4 ∣ M) (A : Finset (ZMod M))
    (hu : ∀ a ∈ A, IsUnit a) (ha : ∀ a ∈ A, ZMod.castHom d (ZMod 4) a = 1) :
    Allowed A := by
  refine ⟨hu,fun p hp => ?_⟩
  have h : (p : ZMod 4) = 1 := by simpa using ha _ hp
  simpa [ZMod.val_natCast,ZMod.val_one_eq_one_mod] using congrArg ZMod.val h

theorem Allowed.pool {M : ℕ} {A : Finset (ZMod M)} (ha : Allowed A) (h : ℕ) :
    Pool ⌊cutoff h⌋₊ (window A h) := by
  intro p hp
  obtain ⟨h₁,_,h₂,h₃⟩ := (mem_primePool A _ _ p).mp hp
  exact ⟨h₁,ha.mod4 p h₃,Nat.le_floor h₂⟩

variable {h M N i D : ℕ} {K : ℝ}

theorem density_floor (hh : K ≤ (h:ℝ)) (hd : cutoff h ≤ K*h*N) :
    exp (78*h) ≤ (N:ℝ) := by
  have h₁ : K*h ≤ exp (2*h) := by
    rw [two_mul,exp_add]
    have h₂ : (h:ℝ) ≤ exp h := by linarith [add_one_le_exp (h:ℝ)]
    exact mul_le_mul (hh.trans h₂) h₂ (by positivity) (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos (2*h))
  rw [← exp_add,show 2*(h:ℝ)+78*h=80*h by ring]
  exact hd.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))

theorem density_threshold (hh : 1 ≤ h) (hn : exp (78*h) ≤ (N:ℝ)) (hi : i ≤ 2*h) :
    10*(4^i * threshold h) ≤ 9*N := by
  have ht : (threshold h : ℝ) ≤ 2 * exp (68*h) := by
    have h₁ : (cutoff h)^(17/20:ℝ) = exp (68*h) := by
      unfold cutoff
      rw [← Real.exp_mul]
      congr 1
      ring
    unfold threshold
    rw [h₁]
    have h₂ := Nat.ceil_lt_add_one (exp_pos (68*h)).le
    linarith [one_le_exp_iff.mpr (show 0 ≤ 68*(h:ℝ) by positivity)]
  have hi' : (4:ℝ)^i ≤ exp (4*h) := by
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    calc
      _ ≤ (exp 2)^i := by
        apply pow_le_pow_left₀ (by norm_num)
        rw [show (2:ℝ)=1+1 by norm_num,exp_add]
        nlinarith
      _ ≤ _ := by
        rw [← exp_nat_mul]
        exact exp_le_exp.mpr (by linarith [show (i:ℝ) ≤ 2*h by exact_mod_cast hi])
  have h₃ : (20:ℝ) ≤ 9 * exp (6*h) := by
    linarith [add_one_le_exp (6*h : ℝ), show (1:ℝ) ≤ h by exact_mod_cast hh]
  have h₄ : (10:ℝ)*(4^i * (threshold h:ℝ)) ≤ 9*N := by
    calc
      _ ≤ 10*(exp (4*h)*(2*exp (68*h))) := by gcongr
      _ = 20*exp (72*h) := by
        rw [show (72:ℝ)*h=4*h+68*h by ring, exp_add]
        ring
      _ ≤ 9*exp (6*h)*exp (72*h) := by gcongr
      _ = 9*exp (78*h) := by rw [mul_assoc,← exp_add,show (6:ℝ)*h+72*h=78*h by ring]
      _ ≤ _ := by gcongr
  exact_mod_cast h₄

theorem lower_endpoint (hh : 1 ≤ h) : exp (79*h) ≤ cutoff h/2 ∧ 3 ≤ cutoff h/2 := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have h₁ : exp (79*h) ≤ cutoff h/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    unfold cutoff
    rw [show (80:ℝ)*h=79*h+h by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (h:ℝ)]) (exp_pos _).le
  exact ⟨h₁,le_trans (by linarith [add_one_le_exp (79*h : ℝ)]) h₁⟩

theorem small_index (hh : 1 ≤ h) (hm : M ≤ h) {g : ℕ} (hg : g ≤ firstCut h) :
    M*g ≤ ⌊(cutoff h/2)^(1/4:ℝ)⌋₊ := by
  have ht : (g:ℝ) ≤ exp (8*h) :=
    (Nat.cast_le.mpr hg).trans (Nat.floor_le (exp_pos _).le)
  have hm' : (M:ℝ) ≤ exp h :=
    (Nat.cast_le.mpr hm).trans (by linarith [add_one_le_exp (h:ℝ)])
  apply Nat.le_floor
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul hm' ht (by positivity) (by positivity)) ?_
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le (lower_endpoint hh).1 (by norm_num : (0:ℝ) ≤ 1/4))
  rw [← exp_add, ← Real.exp_mul]
  exact exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h])

theorem zero_budget (hD : D ≤ h) (hh : 1 ≤ h) (hn : exp (78*h) ≤ (N:ℝ)) :
    6*(D*h^2) ≤ N := by
  have ht : (h:ℝ) ≤ exp h := by linarith [add_one_le_exp (h:ℝ)]
  have hd : (D:ℝ) ≤ exp h := (Nat.cast_le.mpr hD).trans ht
  have h₆ : (6:ℝ) ≤ exp (75*h) := by
    linarith [add_one_le_exp (75*h : ℝ), show (1:ℝ) ≤ h by exact_mod_cast hh]
  have hj : (6:ℝ)*(D*(h:ℝ)^2) ≤ N := by
    calc
      _ ≤ exp (75*h) * (exp h * (exp h)^2) := by gcongr
      _ = exp (78*h) := by rw [pow_two,← exp_add,← exp_add,← exp_add]; congr 1; ring
      _ ≤ _ := hn
  exact_mod_cast hj

theorem zero_count {g j Z : ℕ} {Q : Finset ℕ} (hq : Pool Z Q) (hg : 0 < g)
    (hj : g ≤ 2^j) : (zeros Q g).card ≤ j := by
  have hs : zeros Q g ⊆ g.primeFactors := by
    intro q h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(hq q h₁).1,h₂,hg.ne'⟩
  refine (card_le_card hs).trans ?_
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  calc
    _ = ∏ _ ∈ g.primeFactors, (2:ℕ) := by rw [prod_const]
    _ ≤ ∏ p ∈ g.primeFactors, p :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun p h => (Nat.mem_primeFactors.mp h).1.two_le)
    _ ≤ g := Nat.le_of_dvd hg (Nat.prod_primeFactors_dvd g)
    _ ≤ _ := hj

#print axioms density_threshold
#print axioms small_index
#print axioms zero_count
end
end FourSelmer

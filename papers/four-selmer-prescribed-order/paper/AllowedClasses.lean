import PaperPool

/-! The fixed local conditions defining the actual twisting-prime pool. -/

open Finset Real
namespace FourSelmer
noncomputable section

variable {M : ℕ} [NeZero M]

/-- One can take M = 8 times the product of the primes in B. -/
def classes (M : ℕ) [NeZero M] (B : Finset ℕ) : Finset (ZMod M) := by
  classical
  exact univ.filter fun a : ZMod M =>
    IsUnit a ∧ a.val % 8 = 1 ∧ ∀ b ∈ B, jacobiSym (a.val : ℤ) b = 1

theorem class_one (d : 8 ∣ M) (B : Finset ℕ) : (1 : ZMod M) ∈ classes M B := by
  have h := Nat.le_of_dvd (NeZero.pos _) d
  have : Fact (1 < M) := ⟨by omega⟩
  unfold classes
  rw [mem_filter, ZMod.val_one]
  simp [jacobiSym.one_left]

theorem classes_allowed (d : 8 ∣ M) (B : Finset ℕ) : Allowed (classes M B) := by
  classical
  constructor
  · exact fun a h => (mem_filter.mp h).2.1
  · intro p hp
    have h : (p : ZMod M).val % 8 = 1 := (mem_filter.mp hp).2.2.1
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ d] at h
    omega

omit [NeZero M] in
private theorem class_symbol (p b : ℕ) (hb : b ∣ M) (ho : Odd b)
    (hr : p % 8 = 1) : jacobiSym ((p : ZMod M).val : ℤ) b = jacobiSym (b : ℤ) p := by
  refine Eq.trans ?_ (jacobiSym.quadratic_reciprocity_one_mod_four
    (a:=p) (by omega) ho)
  apply jacobiSym.mod_left'
  rw [ZMod.val_natCast,← Int.natCast_mod,← Int.natCast_mod,Nat.mod_mod_of_dvd _ hb]

/-- Exact membership, including the open lower and closed upper endpoint. -/
theorem actual_pool {B : Finset ℕ} (d : 8 ∣ M) (hb : ∀ b ∈ B, Odd b ∧ b ∣ M)
    {h : ℕ} (hm : M ≤ h) (p : ℕ) :
    p ∈ window (classes M B) h ↔ p.Prime ∧ cutoff h/2 < p ∧ (p:ℝ) ≤ cutoff h ∧
      p % 8 = 1 ∧ ∀ b ∈ B, jacobiSym (b : ℤ) p = 1 := by
  classical
  rw [window,mem_primePool]
  constructor
  · rintro ⟨hp,hl,hu,ha⟩
    obtain ⟨_,hr,hc⟩ := (mem_filter.mp ha).2
    rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ d] at hr
    refine ⟨hp,hl,hu,hr,fun b he => ?_⟩
    rw [← class_symbol p b (hb b he).2 (hb b he).1 hr]
    exact hc b he
  · rintro ⟨hp,hl,hu,hr,hc⟩
    have hlow : (h:ℝ) ≤ cutoff h/2 := by
      unfold cutoff
      linarith [add_one_le_exp (80*h : ℝ), Nat.cast_nonneg (α:=ℝ) h]
    have hmp : M < p := Nat.cast_lt (α:=ℝ) |>.mp
      (((Nat.cast_le.mpr hm).trans hlow).trans_lt hl)
    have hunit := (ZMod.isUnit_iff_coprime p M).mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos _) hmp))
    refine ⟨hp,hl,hu,mem_filter.mpr ⟨mem_univ _,hunit,?_,?_⟩⟩
    · rw [ZMod.val_natCast,Nat.mod_mod_of_dvd _ d,hr]
    · intro b he
      rw [class_symbol p b (hb b he).2 (hb b he).1 hr,hc b he]

theorem modulus_conditions {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b) :
    0 < 8 * ∏ b ∈ B, b ∧ 8 ∣ 8 * ∏ b ∈ B, b ∧
    ∀ b ∈ B, Odd b ∧ b ∣ 8 * ∏ b ∈ B, b := by
  refine ⟨Nat.mul_pos (by decide) (prod_pos fun b h => (hb b h).1.pos),
    dvd_mul_right _ _,fun b h => ⟨(hb b h).2,?_⟩⟩
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun b => b) h) _

#print axioms class_one
#print axioms actual_pool
#print axioms modulus_conditions
end
end FourSelmer

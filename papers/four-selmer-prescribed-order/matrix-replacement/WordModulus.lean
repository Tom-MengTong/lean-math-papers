import GridModel

/-! Products of the distinct letters, with an explicit exponent budget
for each word length. -/
open Finset Real FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {Q : Finset ℕ} {Z k h : ℕ} {κ X : ℝ}
def letters (s : Slot k → Q) : Finset ℕ := univ.image (fun i => (s i).val)
def prodQ (s : Slot k → Q) := modulus (letters s)

lemma present (s : Slot k → Q) (j : Slot k) : (s j).val ∈ letters s :=
  mem_image.mpr ⟨j,mem_univ _,rfl⟩

lemma sub (s : Slot k → Q) : letters s ⊆ Q := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  exact (s i).property

lemma letter_dvd (s : Slot k → Q) (j : Slot k) : (s j).val ∣ prodQ s :=
  dvd_prod_of_mem (fun i => i) (present s j)

lemma factor (hQ : Pool Z Q) (s : Slot k → Q) (i : Slot k) :
    ∃ m, (s i).val.Coprime m ∧ prodQ s = (s i).val * m ∧
      ∀ j, s j ≠ s i → (s j).val ∣ m := by
  let P := (letters s).erase (s i).val
  refine ⟨modulus P,Nat.coprime_prod_right_iff.mpr ?_,
    (mul_prod_erase (letters s) (fun i => i) (present s i)).symm,?_⟩
  · intro q hq
    obtain ⟨hn,hl⟩ := mem_erase.mp hq
    exact (Nat.coprime_primes (hQ _ (s i).property).1 (hQ _ (sub s hl)).1).mpr hn.symm
  · intro j hj
    exact dvd_prod_of_mem (fun p => p) (mem_erase.mpr ⟨mt Subtype.ext hj,present s j⟩)

lemma prod_bound (hQ : Pool ⌊cutoff h⌋₊ Q) (s : Slot k → Q) :
    (prodQ s : ℝ) ≤ exp (160*(k:ℝ)*h) := by
  have hc : (letters s).card ≤ 2*k := card_image_le.trans_eq ((card_univ.trans (slot_card k)))
  have hc' : ((letters s).card : ℝ) ≤ 2*k := by exact_mod_cast hc
  calc
    _ = ∏ q ∈ letters s, (q:ℝ) := by simp [prodQ,modulus]
    _ ≤ ∏ _q ∈ letters s, exp (80*h) := by
      refine Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg q) (fun q hq => ?_)
      exact (Nat.cast_le.mpr (hQ q (sub s hq)).2.2).trans (Nat.floor_le (exp_pos _).le)
    _ ≤ _ := by
      rw [prod_const,←exp_nat_mul,exp_le_exp]
      exact (mul_le_mul_of_nonneg_right hc' (by positivity : (0:ℝ) ≤ 80*h)).trans_eq (by ring)

lemma prod_rpow (hQ : Pool ⌊cutoff h⌋₊ Q) (s : Slot k → Q)
    (hx : 1 ≤ X) (hl : (h:ℝ)^2 ≤ log X / 1000000)
    {c : ℝ} (hk : (k:ℝ) ≤ c*h) (hc : 0 ≤ c) :
    (prodQ s : ℝ) ≤ X^(160*c/1000000 : ℝ) := by
  apply (prod_bound hQ s).trans
  rw [rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hx),exp_le_exp]
  calc
    _ ≤ 160*(c*h)*h := by gcongr
    _ = 160*c*(h:ℝ)^2 := by ring
    _ ≤ 160*c*(log X/1000000) := by gcongr
    _ = _ := by ring

#print axioms prod_rpow
#print axioms factor
end
end FourSelmer.NormGrid

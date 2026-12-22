import TestLaw

open Finset Module LinearMap Matrix FourSelmer.Flip FourSelmer.Reduction FourSelmer.Raw
noncomputable section
namespace FourSelmer.TestLaw
variable {a : ℕ} {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

def chosen (A : Al a) := (matrices (Pi.basisFun F (Fin a))).symm A

lemma chosen_dim (A : Al a) : finrank F (ker (chosen A).val) = nul A.val := by
  rw [kernel_dim (Pi.basisFun F (Fin a)), chosen, Equiv.apply_symm_apply]

lemma chosen_ker (A : Al a) : ker (chosen A).val = ker A.val.mulVecLin := by
  have h := kernel_matrix (Pi.basisFun F (Fin a)) (chosen A)
  rw [Pi.basisFun_equivFun, chosen, Equiv.apply_symm_apply] at h
  simpa [chosen] using h

variable (A : Al a) (R : Y →ₗ[F] Dual F (Vec a))

def clash : Prop := ∃ x : Vec a, x ≠ 0 ∧ R.flip x = 0 ∧ A.val *ᵥ x = 0

omit [FiniteDimensional F Y] in
lemma clean (h : ¬clash A R) :
    ∀ x, (chosen A).val x = 0 → R.flip x = 0 → x = 0 := by
  intro x hx hr
  have h' : x ∈ ker (chosen A).val := hx
  rw [chosen_ker] at h'
  exact by_contradiction fun e => h ⟨x, e, hr, h'⟩

variable [Fintype (forms F Y)]

def conditionalMean (f : ℕ → ℂ) :=
  avg (fun V : forms F Y => f (Nat.card (full (chosen A) R V)))

lemma conditional_eq (h : ¬clash A R) (f : ℕ → ℂ) :
    conditionalMean A R f = model (finrank F (K (chosen A) R)) f := by
  let U := chosen A
  have g := clean A R h
  refine avg_model (fun V => Nat.card (full U R V)) ?_
    (direct_law U R g (Module.finBasis F (K U R))) f
  intro V
  obtain ⟨T, ht⟩ := lift U R
  refine ⟨finrank F (reduced U R V T), Submodule.finrank_le _, ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective _ (raw_bijective U R V T ht g)),
      Module.natCard_eq_pow_finrank (K := F), Nat.card_zmod]

theorem fixed_test (h : ¬clash A R) (c : ℕ) (hc : c + nul A.val ≤ finrank F Y)
    (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖conditionalMean A R f - model (a + finrank F Y) f‖ ≤ 4/3 * (2:ℝ)⁻¹^c := by
  have hd := dim_exact (chosen A) R (clean A R h)
  rw [chosen_dim] at hd
  have hp := parity_nul A.property
  rw [conditional_eq A R h]
  refine (model_gap (by omega) (by omega) f hf).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sub_le_self _ (by positivity)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

#print axioms fixed_test
end FourSelmer.TestLaw

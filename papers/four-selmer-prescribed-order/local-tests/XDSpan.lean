import Columns

/-! Converse to the separating-support argument. In the normalization
with a fixed missing prime there is no all-ones ambiguity. -/
open Finset
noncomputable section
namespace FourSelmer.Local
variable {N r : ℕ} {R : Finset ℕ} {m : List ℕ}

def parityOn (R : Finset ℕ) : Vec →ₗ[F₂] F₂ where
  toFun v := ∑ s ∈ R, v s
  map_add' x y := by simp only [Pi.add_apply,sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,←Finset.smul_sum,RingHom.id_apply]

lemma parity_single (i : ℕ) :
    parityOn R (Pi.single i 1) = if i ∈ R then 1 else 0 := by
  change (∑ j ∈ R, (Pi.single i (1:F₂) : Vec) j) = _
  by_cases h : i ∈ R
  · rw [ite_eq_left h,sum_eq_single_of_mem i h,Pi.single_eq_same]
    exact fun j _ ne => Pi.single_eq_of_ne ne _
  rw [ite_eq_right h]
  exact sum_eq_zero (fun j hj => Pi.single_eq_of_ne (by rintro rfl;exact h hj) _)

lemma sign_zero (x : F₂) : signBit x = 1 ↔ x = 0 := by
  unfold signBit
  split <;> simp_all

theorem erase_support (hf : Squarefree N) (hr : r ∈ N.primeFactors)
    (hs : R ⊆ N.primeFactors) (hn : r ∉ R) (h : Spans N m)
    (hc : ∀ q ∈ m, N.Coprime q)
    (hv : ∀ q ∈ m, jacobiSym (N:ℤ) q = 1 → jacobiSym (modulus R:ℤ) q = 1) :
    R = ∅ := by
  have le : plane N.primeFactors ≤ (parityOn R).ker := by
    rw [←show Submodule.span F₂ (selected N m) = _ from h]
    apply Submodule.span_le.mpr
    rintro v ⟨q,hq,e,rfl⟩
    have c : (modulus N.primeFactors).Coprime q := by
      rw [show modulus N.primeFactors = N from Nat.prod_primeFactors_of_squarefree hf]
      exact hc q hq
    exact (sign_zero _).mp ((subproduct hs c).symm.trans (hv q hq e))
  apply eq_empty_of_forall_notMem
  intro i hi
  have H : Pi.single i (1:F₂) - (Pi.single r 1 : Vec) ∈ plane N.primeFactors := by
    constructor
    · intro j hj
      simp only [Pi.sub_apply,Pi.single_eq_of_ne (show j ≠ i from fun e => hj (e.symm ▸ hs hi)),
        Pi.single_eq_of_ne (show j ≠ r from fun e => hj (e.symm ▸ hr)),sub_self]
    change parityOn N.primeFactors _ = 0
    rw [map_sub,parity_single,parity_single,ite_eq_left (hs hi),ite_eq_left hr,sub_self]
  have v := LinearMap.mem_ker.mp (le H)
  rw [map_sub,parity_single,parity_single,ite_eq_left hi,ite_eq_right hn,sub_zero] at v
  exact one_ne_zero v

#print axioms erase_support
end FourSelmer.Local

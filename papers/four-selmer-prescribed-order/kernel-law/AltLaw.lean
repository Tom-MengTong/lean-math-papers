import KernelLaw
import Parity

/-! Push the exact uniform symmetric law forward to the alternating law. -/
open Matrix Module TauCeti
noncomputable section
namespace FourSelmer.Flip

abbrev Sym (r : ℕ) := {M : Mat (Fin r) // M.IsSymm}
abbrev Al (r : ℕ) := {A : Mat (Fin r) // Alt A}

def law (r j : ℕ) : ℚ :=
  Nat.card {A : Al r // nul A.val = j} / (Nat.card (Al r) : ℚ)

lemma sym_law (r j : ℕ) : symmetricKernelLaw F r j =
    Nat.card {M : Sym r // nul M.val = j} / (Nat.card (Sym r) : ℚ) := by
  have hc : Nat.card (Sym r) = Nat.card F ^ (r+1).choose 2 := by
    rw [Matrix.natCard_isSymm,Fintype.card_fin]
  rw [hc,Nat.cast_pow,symmetricKernelLaw_def]
  congr 2
  exact (Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun M : Mat (Fin r) => M.IsSymm) (fun M => nul M = j))).symm

lemma uniform_product {X Y Z : Type} [Finite Z] [Nonempty Z] (e : X ≃ Y × Z) (p : Y → Prop) :
    (Nat.card {y : Y // p y} : ℚ) / Nat.card Y =
    (Nat.card {x : X // p (e x).1} : ℚ) / Nat.card X := by
  let e' : {x : X // p (e x).1} ≃ {y : Y // p y} × Z :=
    (e.subtypeEquiv (p := fun x => p (e x).1) (q := fun w => p w.1) fun _ => Iff.rfl).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (β := Z) (p := p))
  have h : (Nat.card Z : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := Z)).ne'
  rw [Nat.card_congr e',Nat.card_prod,Nat.card_congr e,Nat.card_prod,
      Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ h]

lemma uniform (r j : ℕ) :
    law r j = Nat.card {M : Sym r // nul ((split (Fin r)) M).1.val = j} /
      (Nat.card (Sym r) : ℚ) :=
  uniform_product (split (Fin r)) (fun A => nul A.val = j)

lemma rounds {r : ℕ} (M : Sym r) :
    let a := nul ((split (Fin r)) M).1.val
    (a = nul M.val ∨ a = nul M.val + 1) ∧ a % 2 = r % 2 := by
  obtain ⟨⟨A,v⟩,rfl⟩ := (split (Fin r)).symm.surjective M
  rw [Equiv.apply_symm_apply]
  exact ⟨gap A.property v, parity_nul A.property⟩

theorem law_zero {r : ℕ} (he : r % 2 = 0) :
    law r 0 = symmetricKernelLaw F r 0 := by
  rw [uniform, sym_law]
  have heq : (fun M : Sym r => nul ((split (Fin r)) M).1.val = 0) =
      (fun M : Sym r => nul M.val = 0) := by
    funext M; apply propext
    have h := rounds M
    dsimp only at h
    omega
  rw [heq]

theorem law_succ {r j : ℕ} (he : (j+1)%2 = r%2) :
    law r (j+1) = symmetricKernelLaw F r (j+1) + symmetricKernelLaw F r j := by
  classical
  rw [uniform, sym_law, sym_law, ← add_div, ← Nat.cast_add]
  let p := fun M : Sym r => nul M.val = j+1
  let q := fun M : Sym r => nul M.val = j
  have hd : Disjoint p q := by
    intro f hf hg M h
    have a : nul M.val = j+1 := hf M h
    have b : nul M.val = j := hg M h
    omega
  have heq : (fun M : Sym r => nul ((split (Fin r)) M).1.val = j+1) =
      (fun M => p M ∨ q M) := by
    funext M; apply propext
    have h := rounds M
    dsimp only [p,q] at *
    omega
  rw [heq, Nat.card_congr (subtypeOrEquiv p q hd), Nat.card_sum]

theorem law_wrong {r j : ℕ} (he : j%2 ≠ r%2) : law r j = 0 := by
  have : IsEmpty {A : Al r // nul A.val = j} :=
    ⟨fun ⟨A,h⟩ => he (h ▸ parity_nul A.property)⟩
  simp [law]
#print axioms law_succ
#print axioms law_zero
#print axioms law_wrong
end FourSelmer.Flip

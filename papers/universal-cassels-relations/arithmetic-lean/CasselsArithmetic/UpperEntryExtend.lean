module

public import CasselsArithmetic.UpperEntryFlip

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Primes CasselsRelations.Frame Delta Mixed
variable {D : ℕ} {g : Closure} (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

theorem choices {σ : G} (e : σ g = g) (D : ℕ) :
    σ (R D g) = R D g ∨ σ (R D g) = -R D g := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow,R,mul_pow,radU_sq,radV_sq]
  simp [map_ofNat,e]

include hg in
theorem extend (p : 0 < D) (k : G → F) (z : Closure)
    (inv : ∀ τ : G, τ (z^2) = z^2)
    (add : ∀ σ ρ : G, σ g = g → ρ g = g → k (σ*ρ) = k σ + k ρ)
    (conj : ∀ τ σ ρ : G, τ g = -g → σ g = g → ρ g = g → σ*τ = τ*ρ → k σ = k ρ)
    (base : ∀ σ : G, σ g = g → σ (R D g) = R D g → σ z = Mixed.sign (k σ) * z)
    (σ : G) (s : σ g = g) : σ z = Mixed.sign (k σ) * z := by
  obtain ⟨τ,t⟩ := flip hg
  have aux (ρ : G) (a : ρ g = g) (b : ρ (τ (R D g)) = τ (R D g)) :
      ρ z = Mixed.sign (k ρ) * z := by
    let γ := τ⁻¹ * ρ * τ
    have f : ρ * τ = τ * γ := by simp [γ,← mul_assoc]
    have c (x : Closure) : τ (γ x) = ρ (τ x) :=
      congrArg (fun y : G => y x) f.symm
    have l : γ g = g := τ.injective (by rw [c,t,map_neg,a])
    have r := τ.injective ((c (R D g)).trans b)
    have j := c z
    rw [base γ l r,map_mul,← conj τ ρ γ t a l f,
      show τ (Mixed.sign (k ρ)) = Mixed.sign (k ρ) by by_cases q : k ρ = 0 <;> simp [Mixed.sign,q]] at j
    have d := sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow τ z 2).symm.trans (inv τ))
    rcases d with m|m <;> simpa only [m,map_neg,mul_neg,neg_inj] using j.symm
  by_cases a : σ (R D g) = R D g
  · exact base σ s a
  by_cases b : σ (τ (R D g)) = τ (R D g)
  · exact aux σ s b
  have na := (choices s D).resolve_left a
  have nb : σ (τ (R D g)) = -τ (R D g) := by
    apply Or.resolve_left _ b
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow,← map_pow,R,mul_pow,radU_sq,radV_sq]
    simp [t,map_ofNat,s]
  obtain ⟨ρ,r,c⟩ := distinction hg p t
  have rr : (σ*ρ) g = g := by simp [AlgEquiv.mul_apply,r,s]
  have two : ρ z = Mixed.sign (k ρ)*z ∧ (σ*ρ) z = Mixed.sign (k (σ*ρ))*z := by
    have lr : ρ (τ (R D g)) = τ (R D g) ∨ ρ (τ (R D g)) = -τ (R D g) := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow,← map_pow,R,mul_pow,radU_sq,radV_sq]
      simp [t,map_ofNat,r]
    rw [map_mul] at c
    rcases choices r D with e|e <;> rcases lr with d|d
    · exact (c (by rw [e,d])).elim
    · exact ⟨base ρ r e,aux _ rr (by rw [AlgEquiv.mul_apply,d,map_neg,nb,neg_neg])⟩
    · exact ⟨aux ρ r d,base _ rr (by rw [AlgEquiv.mul_apply,e,map_neg,na,neg_neg])⟩
    · exact (c (by rw [e,d,neg_mul_neg])).elim
  have u := two.2
  rw [AlgEquiv.mul_apply,two.1,map_mul,add σ ρ s r,Mixed.sign_add,mul_comm (Mixed.sign (k σ)),
    mul_assoc, show σ (Mixed.sign (k ρ)) = Mixed.sign (k ρ) by by_cases q : k ρ = 0 <;> simp [Mixed.sign,q]] at u
  exact mul_left_cancel₀ (Mixed.sign_ne _) u

end UpperEntry
end
end CasselsRelations.Arith

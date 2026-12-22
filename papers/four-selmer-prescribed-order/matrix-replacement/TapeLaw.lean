import UpperSlots
import Mathlib.Algebra.Group.Prod

/-! Exact independent uniform blocks after averaging the padded tape. -/
open Finset Module LinearMap FourSelmer.Flip FourSelmer.Reduction
  FourSelmer.Replace FourSelmer.TestLaw FourSelmer.Raw
noncomputable section
namespace FourSelmer.Chart

lemma push {A B : Type} [Fintype A] [Fintype B] [AddGroup A] [AddCommMonoid B]
    (m : A → B) (ht : ∀ x : B, x+x=0) (ha : ∀ x y, m (x+y) = m x + m y)
    (hs : Function.Surjective m) (f : B → ℂ) :
    mean (fun x => f (m x)) = mean f := by
  have hh (b : B) : mean (fun x => f (m x + b)) = mean (fun x => f (m x)) := by
    obtain ⟨a,rfl⟩ := hs b
    simp_rw [← ha]
    exact mean_translate (fun x => f (m x)) a
  calc
    _ = mean (fun b => mean (fun x => f (m x + b))) := by simp only [hh,mean_const]
    _ = mean (fun x => mean (fun b => f (m x + b))) := mean_swap _
    _ = _ := by
      have e (x : A) : mean (fun b => f (m x + b)) = mean f := by
        unfold mean
        let e : B ≃ B := Function.Involutive.toPerm (fun b => m x + b)
          (fun b => by simp [← add_assoc,ht])
        exact congrArg (fun c : ℂ => c / (Fintype.card B:ℂ)) (Equiv.sum_comp e f)
      simp only [e, mean_const]

variable {a b n : ℕ}
abbrev Mixed (a b : ℕ) := Vec b →ₗ[F] Dual F (Vec a)
def countRad (R : Mixed a b) (U : Ax a) (V : Ax b) : ℕ :=
  Nat.card (full U R V)

def evaluate (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n)
    (R : Mixed a b) (f : ℕ → ℂ) (z : Tape n) : ℂ :=
  f (countRad R (decode e g z).1 (decode e g z).2)

theorem decode_mean [Fintype (Ax a)] [Fintype (Ax b)]
    (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (f : Ax a × Ax b → ℂ) :
    mean (fun x => f (decode e g x)) = mean (fun U => mean (fun V => f (U,V))) := by
  have ht (x : Ax a × Ax b) : x+x = 0 := by
    ext <;> exact twice _
  rw [push _ ht (decode_add e g) (by rintro ⟨U,V⟩; exact ⟨_, decode_write e g U V⟩) f]
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  ring

theorem tape_mean [Fintype (Al a)] [Fintype (Ax b)]
    (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n) (R : Mixed a b) (f : ℕ → ℂ) :
    mean (evaluate e g R f) = avg (fun A : Al a => conditionalMean A R f) := by
  let m := matrices (Pi.basisFun F (Fin a))
  let _ := Fintype.ofEquiv (Al a) m.symm
  refine (decode_mean e g (fun p => f (countRad R p.1 p.2))).trans ?_
  let G := fun U : Ax a => mean (fun V => f (countRad R U V))
  change mean G = mean (fun A => G (m.symm A))
  unfold mean
  rw [Equiv.sum_comp m.symm G, Fintype.card_congr m]

theorem tape_kernel (e : Fin a ↪o Fin n) (g : Fin b ↪o Fin n)
    (R : Mixed a b) (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1)
    (c : ℕ) (hc : 2*c ≤ b) :
    ‖mean (evaluate e g R f) - model (a+b) f‖ ≤
     4/3*(2:ℝ)⁻¹^c + 2*2*(2:ℝ)⁻¹^finrank F (range R.flip) + 2*3*(2:ℝ)⁻¹^c := by
  let _ := Fintype.ofFinite (Al a)
  let _ := Fintype.ofFinite (Al b)
  let _ := Fintype.ofEquiv (Al b) (matrices (Pi.basisFun F (Fin b))).symm
  rw [tape_mean]
  simpa [Vec] using block_estimate R f hf c (by simpa [Vec])

#print axioms tape_mean
#print axioms tape_kernel
end FourSelmer.Chart

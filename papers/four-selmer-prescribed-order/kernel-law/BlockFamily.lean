import OrderTransfer
open Finset Module LinearMap FourSelmer.Flip FourSelmer.Reduction
noncomputable section
namespace FourSelmer.TestLaw

structure Block where
  a : ℕ
  Y : Type
  [add : AddCommGroup Y]
  [sm : Module F Y]
  [fd : FiniteDimensional F Y]
  [fa : Fintype (Al a)]
  [fy : Fintype (forms F Y)]
  R : Y →ₗ[F] Dual F (Vec a)
  c : ℕ
  hc : 2*c ≤ finrank F Y

attribute [local instance] Block.add Block.sm Block.fd Block.fa Block.fy

def Block.dim (d : Block) : ℕ := d.a + finrank F d.Y

def Block.eval (d : Block) (f : ℕ → ℕ → ℂ) : ℂ :=
  avg (fun A : Al d.a => conditionalMean A d.R (f d.dim))

def Block.err (d : Block) : ℝ :=
  4/3*(2:ℝ)⁻¹^d.c + 2*2*(2:ℝ)⁻¹^finrank F (range d.R.flip) + 2*3*(2:ℝ)⁻¹^d.c

variable {A B : Type} [Fintype A] [Fintype B]
def replacement (a : A → ℝ) (r k : A → ℕ) (b : B → ℝ) (D : B → Block) (ξ : ℝ) : Prop :=
  ∀ f : ℕ → ℕ → ℂ, (∀ r n, ‖f r n‖ ≤ 1) →
    ‖(∑ i, (a i:ℂ)*f (r i) (2^(k i))) - ∑ i, (b i:ℂ)*(D i).eval f‖ ≤ ξ

theorem from_blocks {a : A → ℝ} {r k : A → ℕ} {b : B → ℝ} {D : B → Block}
    {ξ : ℝ} (ht : replacement a r k b D ξ) (hb : ∀ i, 0 ≤ b i) :
    testGap a r k b (fun i => (D i).dim) (ξ + ∑ i, b i*(D i).err) := by
  intro f hf
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, (b i:ℂ)*(D i).eval f) _).trans
    (add_le_add (ht f hf) ?_)
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb i)]
  exact mul_le_mul_of_nonneg_left
    (block_estimate (D i).R (f (D i).dim) (hf _) (D i).c (D i).hc) (hb i)

#print axioms from_blocks
end FourSelmer.TestLaw

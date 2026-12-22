import BlockFamily
open Finset FourSelmer.Flip
noncomputable section
namespace FourSelmer.TestLaw

/-- Order conditioning from a whole family of independent-block tests.
The two index types may differ. No independence of the mixed block and
the dimensions is required. -/
theorem block_order {A B : Type} [Fintype A] [Fintype B]
    {m N : ℕ} {a : A → ℝ} {r k : A → ℕ} {b : B → ℝ} {D : B → Block}
    {g δ ξ : ℝ} (ht : replacement a r k b D ξ)
    (hn : 3 ≤ N) (hm : N ≤ 2*m) (hb : ∀ i, 0 ≤ b i) (hb' : ∑ i, b i ≤ 1)
    (hg : g ∈ Set.Icc (0:ℝ) 1) (hd : 0 ≤ δ)
    (hl : ∀ j, j < N → |expected m b (fun i => (D i).dim) j - g| ≤ δ)
    (h : ξ + (∑ i, b i*(D i).err) + sliceError m N δ < 2*g) :
    let p := observed m a r k
    let s := ∑' j, p j
    let ε := ξ + (∑ i, b i*(D i).err) + sliceError m N δ
    Summable p ∧ |s-2*g| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |p j/s - mu j|) ∧
    ∑' j, |p j/s - mu j| ≤ 2*ε/(2*g-ε) :=
  transferred (from_blocks ht hb) hn hm hb hb' hg hd hl h
#print axioms block_order
end FourSelmer.TestLaw

import PrimeGaps07998.FreezeBins
import PrimeGaps07998.SelectSlot

/-! Disjoint reassembly of all bins. The distribution of the remaining coordinates is unrestricted within a bin. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L c C y z R : ℝ} {G : Finset ι} {A : Sets ι} {f : Weights ι}
  {i : ι} {N T : ℕ}

def coarse (L R : ℝ) (G : Finset ι) (i : ι) (x : Tuple ι) :=
  prodAt (G.erase i) x * pin L R (x i)

omit [Fintype ι] in
theorem pin_approx (L : ℝ) (hi : i ∈ G) (hr : 0 < R) {x : Tuple ι} (hx : R ≤ x i) :
    coarse L R G i x ≤ prodAt G x ∧
      (prodAt G x:ℝ) ≤ coarse L R G i x * (1+thin L) := by
  obtain ⟨h₁,h₂⟩ := pin_range L hr hx
  have he : prodAt G x = prodAt (G.erase i) x * x i := (prod_erase_mul G x hi).symm
  rw [he,coarse,Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)⟩

def chunk (L R : ℝ) (S : Finset ℕ) (j : ℕ) :=
  S.filter (fun m => tick L R m = j)
def wholeSum (A : Sets ι) (i : ι) (w : Tuple ι → ℝ) (f : ℕ → ℝ) (S : Finset ℕ) (y z : ℝ) :=
  ∑ v ∈ grid A (others i), ∑ m ∈ S, w v * f m * kernel y z (prodAt (others i) v) m

def exposed (L R : ℝ) (G : Finset ι) (i : ι) (f : Weights ι)
    (N T j : ℕ) (v : Tuple ι) :=
  wtAt (others i) f v * gate N T (prodAt (G.erase i) v * start L R j)

theorem coarse_eq (L : ℝ) (G : Finset ι) (f : Weights ι) (N T : ℕ) (y z : ℝ)
    (hr : 0 < R) (hhi : ∀ m ∈ A i, (m:ℝ) ≤ 2*R) :
    frozen A f N T y z (coarse L R G i) =
      ∑ j ∈ ticks L, wholeSum A i (exposed L R G i f N T j) (f i)
        (chunk L R (A i) j) y z := by
  rw [frozen,sum_inject i]
  unfold wholeSum
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_fiberwise_of_maps_to (fun m hm => tick_mem L hr (hhi m hm))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun m hm => ?_
  have hj := (mem_filter.mp hm).2
  rw [coarse,inject_erase,inject_self,pin,hj,inject_wt,inject_prod,separated,exposed]
  ring

theorem coarse_price (h : Ample L c C) (e : Fejer.Ends L y z)
    (hN : Level L N) (hT : Level L T) (hd : Fintype.card ι ≤ 16)
    (ha : Positive A) (hf : Small L A f)
    (hq : ∀ x ∈ full A, (prodAt Gᶜ x:ℝ) ≤ p L 2)
    (hi : i ∈ G) (hr : 0 < R) (hs : ∀ m ∈ A i, R ≤ m) :
    |total A G f N T y z - frozen A f N T y z (coarse L R G i)| ≤ B L^34 * goal L :=
  freeze_price h e hN hT hd ha hf hq _ (fun _ hx => pin_approx _ hi hr (hs _ (mem_full.mp hx i)))

end PrimeGaps.HB

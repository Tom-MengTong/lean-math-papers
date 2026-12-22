import PivotOrder

/-! Reversible coding of two subsets of the pivots in the exact tag
type used by the Fourier estimate. The unused final coordinate is zero. -/
open Finset FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {n h t : ℕ} {H A K T : Finset ℕ}

def pack (t : ℕ) (H A : Finset ℕ) : Bits (Fin t) := fun i =>
  if e : i.val < H.card then if H.orderEmbOfFin rfl ⟨i.val,e⟩ ∈ A then 1 else 0 else 0

def unpack (H : Finset ℕ) (v : Bits (Fin t)) := H.filter fun j =>
  ∃ i : Fin t, ∃ e : i.val < H.card, H.orderEmbOfFin rfl ⟨i.val,e⟩ = j ∧ v i = 1

lemma unpack_sub (H : Finset ℕ) (v : Bits (Fin t)) : unpack H v ⊆ H := filter_subset _ _

lemma unpack_pack (ha : A ⊆ H) (ht : H.card ≤ t) : unpack H (pack t H A) = A := by
  ext j
  rw [unpack,mem_filter]
  constructor
  · rintro ⟨_,i,e,rfl,hv⟩
    rw [pack,dite_eq_left e] at hv
    split at hv
    · assumption
    · contradiction
  · intro hj
    have hH := ha hj
    have hm : j ∈ Set.range (H.orderEmbOfFin rfl) := by
      rw [range_orderEmbOfFin]; exact hH
    obtain ⟨i,rfl⟩ := hm
    refine ⟨hH,⟨i.val,i.isLt.trans_le ht⟩,i.isLt,rfl,?_⟩
    rw [pack,dite_eq_left i.isLt,ite_eq_left hj]

def Piv (y : Part n h) := indices y.2.1.val
def sourceMask (y : Part n h) := unpack (Piv y) y.2.2.1
def targetMask (y : Part n h) := unpack (Piv y) y.2.2.2
lemma piv_mem {y : Part n h} {i : ℕ} (hi : i ∈ Piv y) : i < n := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.isLt
lemma piv_card (y : Part n h) : (Piv y).card = y.1.val := by
  rw [Piv,indices_card]
  exact (mem_powersetCard.mp y.2.1.property).2

def tag (n h t : ℕ) (H K T : Finset ℕ) (lt : t < h.sqrt)
    (hr : H ⊆ range n) (hc : H.card = t) : Part n h :=
  ⟨⟨t,lt⟩,⟨clip n H,mem_powersetCard.mpr ⟨subset_univ _,(clip_card hr).trans hc⟩⟩,
    pack (t+1) H K,pack (t+1) H T⟩

lemma tagPiv {lt : t < h.sqrt} {hr : H ⊆ range n} {hc : H.card = t} :
    Piv (tag n h t H K T lt hr hc) = H := unclip hr

lemma tagSource {lt : t < h.sqrt} {hr : H ⊆ range n} {hc : H.card = t} (hk : K ⊆ H) :
    sourceMask (tag n h t H K T lt hr hc) = K := by
  rw [sourceMask,tagPiv]
  exact unpack_pack hk (by dsimp [tag]; omega)

lemma tagTarget {lt : t < h.sqrt} {hr : H ⊆ range n} {hc : H.card = t} (ht : T ⊆ H) :
    targetMask (tag n h t H K T lt hr hc) = T := by
  rw [targetMask,tagPiv]
  exact unpack_pack ht (by dsimp [tag]; omega)

def moving (i : Fin n) (y : Part n h) := Order.place (clip n (Piv y)) i
lemma moving_val (i : Fin n) (y : Part n h) : (moving i y).val = atIndex n (Piv y) i := rfl

#print axioms tagSource
#print axioms tagTarget
end
end FourSelmer.Pick

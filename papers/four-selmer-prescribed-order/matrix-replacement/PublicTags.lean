import PublicExpand

/-! Sum the upper bounds over all tags using one position per tag. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Observe
variable {n h : ℕ} {l k : ℤ} {X Y : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {u : Test (n+1)} {c : ℕ → ℂ}

def Slice (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (l k : ℤ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (X Y : ℝ) :=
  ∀ y : Part (n+1) h, ∀ r ∈ tuples n Q, ∃ w : Trace y,
    Compatible P Q G D t i v C y r w ∧ Seen Q G D t l k i v C y r w ∧ Extends Q h X Y w

theorem build_tags (hg : ∀ m ∈ tuples (n+1) Q, G m ⊆ P)
    (H : Slice P Q G D t l k i v C X Y) (hu : bounded u) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    Tagged Q n h X Y (fun m => ‖direction G c (readout u l k t D) (actual D) i v m‖) := by
  have build (y : Part (n+1) h) (r : ↥(tuples n Q)) :=
    (H y r.val r.property).elim fun _ h => piece_cells h.1 h.2.2 h.2.1 hu hc
  choose W hw he using build
  refine fees_tagged W hw C _ fun m hm => ?_
  rw [split_direction (hg m hm) C]
  conv_rhs => rw [Fintype.sum_sigma]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  obtain ⟨hr,hq⟩ := mem_product.mp (remove_mem hm (C.pos y))
  let r := (removeAt (C.pos y) m).1
  let q := (removeAt (C.pos y) m).2
  have hput : ins C y r q = m := put_remove hm _
  have hv := he y ⟨r,hr⟩ q hq (by rw [hput]; exact hm)
  change ‖partTotal P G D t l k i v C u c y (ins C y r q)‖ ≤ _ at hv
  rw [hput] at hv
  refine hv.trans (sum_le_sum fun e _ => ?_)
  have hfee := fee_erase (C:=C) W ⟨y,e⟩ hr q
  change fee C W ⟨y,e⟩ (ins C y r q) = _ at hfee
  rw [hput] at hfee
  exact hfee.ge


#print axioms build_tags
end FourSelmer.Chart.Observe

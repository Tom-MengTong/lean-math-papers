import ColumnExpansion

/-! The tagged decomposition is a consequence, not a hypothesis. The
deleted tuple determines one integer domain for *all* completing primes. -/
open Finset FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart
variable {n h : ℕ} {X Y : ℝ} {P Q : Finset ℕ} {D : Data (n+1)}
  {G : List ℕ → Finset ℕ} {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {u : Test} {c : ℕ → ℂ}

lemma cell_nonneg (t : Cell) (q : ℕ) : 0 ≤ t.cost q := by
  refine add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => ?_)
  split <;> norm_num

abbrev Builder (n h : ℕ) (Q : Finset ℕ) :=
  ∀ y : Part (n+1) h, ↥(tuples n Q) → Column y → Cell

def fee (C : Cut (n+1) h) (W : Builder n h Q)
    (x : Item (n+1) h) (m : List ℕ) : ℝ :=
  let z := removeAt (C.pos x.1) m
  if hz : z.1 ∈ tuples n Q then (W x.1 ⟨z.1,hz⟩ x.2).cost z.2 else 0

lemma fee_erase (W : Builder n h Q) (x : Item (n+1) h)
    {r : List ℕ} (hr : r ∈ tuples n Q) (q : ℕ) :
    fee C W x (ins C x.1 r q) = (W x.1 ⟨r,hr⟩ x.2).cost q := by
  unfold fee ins
  rw [remove_put hr]
  simp only [dite_eq_left hr]

lemma fees_tagged (W : Builder n h Q)
    (hv : ∀ y r e, (W y r e).Valid Q h X Y) (C : Cut (n+1) h)
    (f : List ℕ → ℝ) (hf : ∀ m ∈ tuples (n+1) Q, f m ≤ ∑ x, fee C W x m) :
    Tagged Q n h X Y f := by
  let F : Tag (n+1) h → List ℕ → ℝ :=
    Function.extend asTag (fee C W) 0
  have eq (x) : F (asTag x) = fee C W x := asTag_inj.extend_apply _ _ _
  refine ⟨univ.image asTag,F,fun m hm => ?_,?_⟩
  · rw [sum_image asTag_inj.injOn]
    simp_rw [eq]
    exact hf _ hm
  · intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    refine ⟨C.pos x.1,fun r hr => Or.inr ⟨W x.1 ⟨r,hr⟩ x.2,hv _ _ _,?_⟩⟩
    intro q _
    rw [eq,extendZero]
    split
    · exact le_of_eq (fee_erase W x hr q)
    · exact cell_nonneg _ _

def Slice (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (X Y : ℝ) :=
  ∀ y : Part (n+1) h, ∀ r ∈ tuples n Q, ∃ w : Trace y,
    Compatible P Q G D t i v C y r w ∧ Extends Q h X Y w

theorem build_tags (hg : ∀ m ∈ tuples (n+1) Q, G m ⊆ P)
    (H : Slice P Q G D t i v C X Y) (hu : bounded u) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    Tagged Q n h X Y (fun m => ‖direction G c (readout t D u) (actual D) i v m‖) := by
  have build (y : Part (n+1) h) (r : ↥(tuples n Q)) :=
    (H y r.val r.property).elim fun _ h => piece_cells h.1 h.2 hu hc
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
  change ‖partTotal P G D t i v C u c y (ins C y r q)‖ ≤ _ at hv
  rw [hput] at hv
  refine hv.trans (sum_le_sum fun e _ => ?_)
  have hfee := fee_erase (C:=C) W ⟨y,e⟩ hr q
  change fee C W ⟨y,e⟩ (ins C y r q) = _ at hfee
  rw [hput] at hfee
  exact hfee.ge

def Plan (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ)
    (h : ℕ) (X Y : ℝ) :=
  ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, Slice P Q G D t i v C X Y

theorem Plan.directions (hg : ∀ m ∈ tuples (n+1) Q, G m ⊆ P)
    (H : Plan P Q G D t h X Y) : perDirection P Q h X Y G D t := by
  intro u hu c hc i v hv
  obtain ⟨C,hc'⟩ := H i v hv
  exact build_tags hg hc' hu hc

#print axioms fees_tagged
#print axioms Plan.directions
end FourSelmer.Chart

import QBox
import QRectangle

/-! The total number of points is uniform even for four unrelated
nonzero coefficients. Crossing the two copies of a binary form
leaves one independent rescaling on each difference of squares. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Box
noncomputable section

def binary (c a : ℤ) (x : Pair) := c*x.1^2 - a*x.2^2

lemma binary_energy (P : ℕ) {c a : ℤ} (hc : c ≠ 0) (ha : a ≠ 0) :
    energy P (binary c a) ≤ energy P diff := by
  have hs : energy P (binary c a) ≤
      (hits P (fun x => c*diff x) (fun x => a*diff x)).card := by
    refine card_le_card_of_injOn cross ?_ ?_
    · intro x hx
      obtain ⟨hm,he⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_,?_⟩
      · simp only [Quad.cube,cross,mem_product] at hm ⊢
        exact ⟨⟨hm.1.1,hm.2.1⟩,hm.1.2,hm.2.2⟩
      simp only [binary,cross,diff] at he ⊢
      linarith
    · exact (show Function.Injective cross from
        Function.LeftInverse.injective (g:=cross) (fun _ => rfl)).injOn
  have h := cauchy P (fun x => c*diff x) (fun x => a*diff x)
  rw [injective P diff (fun z => c*z) (mul_right_injective₀ hc),
    injective P diff (fun z => a*z) (mul_right_injective₀ ha)] at h
  omega

lemma enclosed (G : Rect) (h : G.Size) : G.cube ⊆ Quad.cube G.P := by
  have b (n : ℕ) (v : n ≤ 4*G.P+1) : initialBlock G.P n ⊆ Quad.interval G.P := by
    rw [← full_prefix]
    unfold initialBlock
    exact Ico_subset_Ico le_rfl (by omega)
  exact product_subset_product (product_subset_product (b _ h.sides.1.1) (b _ h.sides.1.2))
    (product_subset_product (b _ h.sides.2.1) (b _ h.sides.2.2))

lemma volume (G : Rect) (h : G.Size) : G.T.card ≤ energy G.P diff := by
  have hc : G.c ≠ 0 := by have := h.c.1; omega
  have hd : G.d ≠ 0 := by have := h.d.1; omega
  have ha : G.A ≠ 0 := by have := h.a.1; omega
  have hb : G.B ≠ 0 := by have := h.b.1; omega
  have e : G.T ⊆ hits G.P (binary G.c G.A) (fun x => G.b - binary G.d G.B x) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨enclosed G h u,eq_sub_iff_add_eq.mpr v⟩
  refine (card_le_card e).trans ?_
  have t := cauchy G.P (binary G.c G.A) (fun x => G.b - binary G.d G.B x)
  rw [injective G.P (binary G.d G.B) (fun z => G.b-z) (by
    intro x y h; exact sub_right_inj.mp h)] at t
  have := binary_energy G.P hc ha
  have := binary_energy G.P hd hb
  omega

theorem general_points (G : Rect) (h : G.Size) :
    (G.T.card:ℝ) ≤ 7200*G.P^2 * log (2*G.P) := by
  have hp : 1 ≤ G.P := by have := h.big; omega
  refine (Nat.cast_le.mpr ((volume G h).trans (difference G.P))).trans
    ((count_cover (by omega)).trans ?_)
  push_cast
  exact numeric (by exact_mod_cast hp)

#print axioms general_points
end
end FourSelmer.Arc.Box

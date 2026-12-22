import RMSeed

/-! Pass from the two possible orientations to a residue of p.
Each image has at most two preimages; no choice of root affects the bit. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Diag
noncomputable section
variable {a : ℕ} [Fact a.Prime] {x y L K : ZMod a} {b : Bool}

def orient (L K x : ZMod a) := K / (-L) * (x+1)^2

lemma two (hl : L ≠ 0) (hk : K ≠ 0) (s : Finset (ZMod a)) :
    s.card ≤ 2 * (s.image (orient L K)).card := by
  rw [card_eq_sum_card_fiberwise (f:=orient L K)
    (t:=s.image (orient L K)) (fun x hx => mem_image_of_mem _ hx)]
  refine le_trans (sum_le_sum (g:=fun _ => 2) ?_) (by simp [mul_comm])
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  refine (card_le_card (t:={x,-x-2}) ?_).trans ((card_insert_le _ _).trans (by rw [card_singleton]))
  intro z hz
  have he := mul_left_cancel₀ (div_ne_zero hk (neg_ne_zero.mpr hl)) (mem_filter.mp hz).2
  rw [mem_insert,mem_singleton]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with H|H
  · exact Or.inl (add_right_cancel H)
  · right; linear_combination H

lemma good_at (hl : L ≠ 0) (hk : K ≠ 0)
    (hc : chi a L = 1) (hd : chi a K = 1) (hn : chi a (-1) = 1)
    (h : x ∈ seeds a b) :
    chi a (orient L K x) = 1 ∧ chi a (L * orient L K x + K) = 1 ∧
      chi a (Place.rootPick (-L * orient L K x / K) - 1) = if b then 1 else -1 := by
  obtain ⟨hp,h1,h2⟩ := seeds_spec h
  have hs : chi a (K / -L) = 1 := by
    have he := chi_prod (K / -L) (-L)
    have hh : chi a (-L) = 1 := by rw [←neg_one_mul L,chi_prod,hn,hc,one_mul]
    rwa [div_mul_cancel₀ _ (neg_ne_zero.mpr hl),hd,hh,mul_one,eq_comm] at he
  constructor
  · rw [orient,chi_prod,hs,sq,chi_prod,chi_sq hp,one_mul]
  constructor
  · have he : L * orient L K x + K = -1 * K * (x*(x+2)) := by
      unfold orient
      field_simp; ring
    rw [he,chi_prod,chi_prod,hn,hd,chi_prod,h1,h2]
    split <;> norm_num
  · have he : -L * orient L K x / K = (x+1)^2 := by unfold orient; field_simp
    rw [he]
    exact seed_oriented h hn

#print axioms two
#print axioms good_at
end
end FourSelmer.Diag

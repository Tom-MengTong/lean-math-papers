import QPrimitive
import QRate
/-! Count directions by height. The number of translations along
each primitive line is squared, producing a harmonic sum. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Box
noncomputable section
variable {H m : ℕ}

lemma ints_card (H : ℕ) : (ints H).card = 2*H+1 := by
  rw [ints,Int.card_Icc]; omega

lemma count (h : 0 < H) : (ints H).card ≤ 3*H := by
  rw [ints_card]; omega

lemma count_rim (h : 0 < m) : (rim m).card ≤ 12*m := by
  have e : (border m).card ≤ 2 := (card_insert_le _ _).trans (by rw [card_singleton])
  refine (card_union_le _ _).trans ?_
  rw [card_product,card_product]
  exact (add_le_add (Nat.mul_le_mul e (count h)) (Nat.mul_le_mul (count h) e)).trans_eq (by ring)

lemma count_chart (h : 0 < m) (hle : m ≤ H) :
    (chart H m).card * m ≤ 108 * H^2 := by
  have hc := count (Nat.div_pos hle h)
  have ht := card_image_le (s:=rim m ×ˢ (ints (H/m) ×ˢ ints (H/m))) (f:=draw)
  rw [card_product,card_product] at ht
  calc
    _ ≤ (12*m * (3*(H/m) * (3*(H/m)))) * m :=
      Nat.mul_le_mul_right m (ht.trans (Nat.mul_le_mul (count_rim h) (Nat.mul_le_mul hc hc)))
    _ = 108 * (H/m*m)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left 108 (Nat.pow_le_pow_left (Nat.div_mul_le_self H m) 2)

lemma count_cover (h : 0 < H) :
    ((cover H).card:ℝ) ≤ 9*(H:ℝ)^2 + 108*(H:ℝ)^2 * (1+log H) := by
  have he : (nulls H).card ≤ 9*H^2 := by
    unfold nulls
    refine card_image_le.trans ?_
    rw [card_product]
    exact (Nat.mul_le_mul (count h) (count h)).trans_eq (by ring)
  have hs := (card_union_le (nulls H) ((Icc 1 H).biUnion (chart H))).trans
    (Nat.add_le_add he card_biUnion_le)
  apply (Nat.cast_le (α:=ℝ) |>.mpr hs).trans
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (har_le H) (by positivity))
  rw [←Residue.harm,mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast (show 0 < m from h1))]
  exact_mod_cast count_chart h1 h2

#print axioms count_cover
end
end FourSelmer.Arc.Box

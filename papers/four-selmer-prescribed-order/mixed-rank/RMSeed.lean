import AffineBits
import MixedRamEval

/-! Both signs occur on a large set of common positions. First count
the consecutive offsets u-1, u+1 with prescribed equal signs. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Diag
noncomputable section
variable {a : ℕ} [Fact a.Prime] {x : ZMod a}
def seeds (a : ℕ) [Fact a.Prime] (b : Bool) :=
  (Signs.cell (1:ZMod a) 2 b b) \ {0,-1,-2}

lemma seeds_card (ha : 34 ≤ a) (b : Bool) : a ≤ 8*(seeds a b).card := by
  have hc : ringChar (ZMod a) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hn : (2:ZMod a) ≠ 0 := by
    have hv : a.Coprime 2 := Nat.Prime.coprime_iff_not_dvd (Fact.out : a.Prime) |>.mpr
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    simpa using ((ZMod.isUnit_iff_coprime 2 a).mpr hv.symm).ne_zero
  have h := Signs.cell_error hc (one_ne_zero (α:=ZMod a)) hn b b
  rw [ZMod.card,abs_le] at h
  let z : Finset (ZMod a) := {0,-1,-2}
  have hz : z.card ≤ 3 := by
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by rw [card_singleton])))
  have hd := card_le_card (show Signs.cell (1:ZMod a) 2 b b ⊆ seeds a b ∪ z from
    fun t ht => by
      by_cases he : t ∈ z
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,he⟩))
  have hj := hd.trans (card_union_le _ _)
  omega

lemma bit_chi (hx : x ≠ 0) {b : Bool} (hb : Signs.bit x = b) :
    chi a x = if b then 1 else -1 := by
  subst b
  rw [ch_eq]
  rcases quadraticChar_dichotomy hx with h|h <;> norm_num [Signs.bit,h]

lemma seeds_spec {b : Bool} (h : x ∈ seeds a b) :
    x + 1 ≠ 0 ∧ chi a x = (if b then 1 else -1) ∧
      chi a (x+2) = (if b then 1 else -1) := by
  simp only [seeds,mem_sdiff,Signs.cell,mem_filter,mem_univ,true_and,one_mul,
    mem_insert,mem_singleton,not_or] at h
  exact ⟨fun e => h.2.2.1 (eq_neg_of_add_eq_zero_left e),
    bit_chi h.2.1 h.1.1,bit_chi (fun e => h.2.2.2 (eq_neg_of_add_eq_zero_left e)) h.1.2⟩

lemma seed_oriented {b : Bool} (h : x ∈ seeds a b) (hn : chi a (-1) = 1) :
    chi a (Place.rootPick ((x+1)^2) - 1) = if b then 1 else -1 := by
  have he : Place.rootPick ((x+1)^2) ^ 2 = (x+1)^2 := by
    have hs : ∃ y : ZMod a, y^2 = (x+1)^2 := ⟨_,rfl⟩
    rw [Place.rootPick,dite_eq_left hs]; exact hs.choose_spec
  obtain ⟨_,hc,hd⟩ := seeds_spec h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h'|h'
  · rwa [h',add_sub_cancel_right]
  · rw [h',show -(x+1)-1 = (-1)*(x+2) by ring,chi_prod,hn,one_mul,hd]

#print axioms seeds_card
#print axioms seed_oriented
end
end FourSelmer.Diag

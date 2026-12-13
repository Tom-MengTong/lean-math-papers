module

public import VisibilityTwins.Halving
public import Mathlib.NumberTheory.Height.EllipticCurve
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

/-! Rank zero by height descent. We only need the approximate parallelogram
law and Northcott finiteness from mathlib, not finite generation as an input. -/
namespace VisibilityTwins
open WeierstrassCurve Affine

/-- If multiplication by n maps mG onto itself, Northcott and a lower
bound on height growth imply that every element has finite order. -/
theorem torsion_by_growth {G : Type*} [AddCommGroup G] (h : G → ℝ)
    (finite : ∀ B, {P : G | h P ≤ B}.Finite)
    (m n : ℕ) (hm : m ≠ 0) (hn : 1 < n) (w c : ℝ) (hw : 2 ≤ w)
    (hg : ∀ Q, w*h Q ≤ h (n • Q)+c)
    (half : ∀ P : G, ∃ Q, m • P = n • (m • Q)) (P : G) : IsOfFinAddOrder P := by
  let B := max (max 0 c) (h (m • P))
  have hB : h (m • P) ≤ B := le_max_right _ _
  have hc : c ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have h0 : 0 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  let S := {R : G | h R ≤ B ∧ ∃ T, R = m • T}
  let f : G → G := fun Q => n • Q
  have hs : S.Finite := (finite B).subset (fun _ hr => hr.1)
  have sub : S ⊆ f '' S := by
    rintro R ⟨hr,T,rfl⟩
    obtain ⟨Q,hq⟩ := half T
    have he := hg (m • Q)
    rw [← hq] at he
    exact ⟨m • Q,⟨by nlinarith, Q,rfl⟩,hq.symm⟩
  have eq := Set.eq_of_subset_of_ncard_le sub (Set.ncard_image_le hs) (hs.image f)
  have mem (j : ℕ) : (n^j:ℕ) • (m • P) ∈ S := by
    induction j with
    | zero => rw [pow_zero,one_smul]; exact ⟨hB,P,rfl⟩
    | succ j ih =>
      rw [pow_succ',mul_smul,eq]
      exact ⟨_,ih,rfl⟩
  have := hs.to_subtype
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨_,mem n⟩ : S))
  have ee : (n^i:ℕ) • (m • P) = (n^j:ℕ) • (m • P) := congrArg Subtype.val he
  have ht {l M : ℕ} (hlt : l < M)
      (e : (n^l:ℕ) • (m • P) = (n^M:ℕ) • (m • P)) : IsOfFinAddOrder (m • P) := by
    have hlt' : (n^l:ℕ) < n^M := pow_lt_pow_right₀ hn hlt
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n^M-n^l, Nat.sub_pos_of_lt hlt',by
        apply add_right_cancel (b := (n^l:ℕ) • (m • P))
        rw [← add_smul, Nat.sub_add_cancel hlt'.le,zero_add,e]⟩
  have hh : IsOfFinAddOrder (m • P) := (lt_or_gt_of_ne hne).elim (fun h => ht h ee)
    (fun h => ht h ee.symm)
  exact hh.of_nsmul hm

/-- An elementary form of the weak two-descent conclusion. -/
theorem finite_of_two_classes {a b : ℚ} (hd : (C a b).Δ ≠ 0)
    (h : TwoClasses a b) (h' : TwoClasses (-2*a) (a^2-4*b)) :
    Finite (C a b).Point := by
  let W := C a b
  have : W.IsElliptic := W.isElliptic_iff.mpr (isUnit_iff_ne_zero.mpr hd)
  have hb : b ≠ 0 := by intro e; simp [disc,e] at hd
  have hc : a^2-4*b ≠ 0 := by intro e; rw [disc,e,mul_zero] at hd; exact hd rfl
  obtain ⟨c,he⟩ := approx_parallelogram_law W
  have ht : ∀ P : W.Point, IsOfFinAddOrder P := by
    apply torsion_by_growth Point.naiveHeight (finite_naiveHeight_le W) 2 2
      (by decide) (by decide) 4 (c+(0 : W.Point).naiveHeight) (by norm_num)
    swap
    · simpa only [two_smul] using Halving.double_halves hb hc h h'
    intro Q
    rw [two_smul]
    have hu := (abs_le.mp (he Q Q)).1
    rw [sub_self] at hu
    linarith
  have : Finite (AddCommGroup.torsion W.Point) := finite_torsion
  exact Finite.of_injective
    (fun P : W.Point => (⟨P,(AddCommGroup.mem_torsion P).mpr (ht P)⟩ :
      AddCommGroup.torsion W.Point)) (fun _ _ e => congrArg Subtype.val e)

namespace Input
variable (i : Input)

/-- Rank zero on both twists. The conclusion is finiteness of their actual
mathlib groups of rational points. -/
theorem rational_points_finite :
    Finite (E (i.D:ℚ)).Point ∧ Finite (Twin (i.D:ℚ)).Point := by
  have hd : (i.D:ℚ) ≠ 0 := by exact_mod_cast i.D_pos.ne'
  constructor
  · apply finite_of_two_classes (E_smooth hd) i.E_classes
    convert i.twin_classes using 1 <;> ring
  · apply finite_of_two_classes (twin_smooth hd) i.twin_classes
    convert Halving.rescale_classes i.E_classes using 1 <;> ring

end Input
end VisibilityTwins

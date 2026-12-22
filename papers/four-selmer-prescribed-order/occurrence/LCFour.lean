import FNNorm
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! On a finite field, a split cubic algebra has at most four norm-one
square classes. The injective code uses the characters at the first
two roots. The third one is recovered from the norm. -/
open WeierstrassCurve.Affine
noncomputable section
namespace FourSelmer.Family.Residue
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a b : K}

lemma same_char (ha : a ≠ 0) (hb : b ≠ 0) (h : quadraticChar K a = quadraticChar K b) :
    ∃ i, b = a*i^2 := by
  have e : quadraticChar K (b/a) = 1 := by
    apply mul_right_cancel₀ (mt quadraticChar_eq_zero_iff.mp ha)
    rw [←map_mul,div_mul_cancel₀ _ ha,one_mul,h]
  obtain ⟨x,hx⟩ := (quadraticChar_one_iff_isSquare (div_ne_zero hb ha)).mp e
  exact ⟨x,by rw [sq,←hx,mul_div_cancel₀ _ ha]⟩

lemma same_bit (ha : a ≠ 0) (hb : b ≠ 0)
    (h : decide (quadraticChar K a = 1) = decide (quadraticChar K b = 1)) :
    quadraticChar K a = quadraticChar K b := by
  rcases quadraticChar_dichotomy ha with A|A <;>
    rcases quadraticChar_dichotomy hb with B|B <;> simp_all

open scoped Classical in
theorem norm_bound {W : WeierstrassCurve.Affine K} {U V : K} (e : Separated W U V) :
    Finite W.normM.ker ∧ Nat.card W.normM.ker ≤ 4 := by
  choose a b c r using fun z : W.normM.ker => triple_exists W U V z.val
  let f : W.normM.ker → Bool × Bool := fun z =>
    (decide (quadraticChar K (a z) = 1),decide (quadraticChar K (b z) = 1))
  have n (z : W.normM.ker) :
      quadraticChar K (a z) * quadraticChar K (b z) * quadraticChar K (c z) = 1 := by
    obtain ⟨H,A,B,C⟩ := (r z).norm e
    rw [←map_mul,←map_mul, quadraticChar_one_iff_isSquare (mul_ne_zero (mul_ne_zero A B) C)]
    exact H.mp z.property
  have inj : Function.Injective f := by
    intro x y h
    obtain ⟨_,A,B,C⟩ := (r x).norm e
    obtain ⟨_,A',B',C'⟩ := (r y).norm e
    have i := same_bit A A' (congrArg Prod.fst h)
    have j := same_bit B B' (congrArg Prod.snd h)
    have k : quadraticChar K (c x) = quadraticChar K (c y) := by
      apply mul_left_cancel₀ (mul_ne_zero (mt quadraticChar_eq_zero_iff.mp A)
        (mt quadraticChar_eq_zero_iff.mp B))
      rw [n,i,j,n]
    obtain ⟨u,hu⟩ := same_char A A' i
    obtain ⟨v,hv⟩ := same_char B B' j
    obtain ⟨w,hw⟩ := same_char C C' k
    exact Subtype.ext ((r x).compare (r y) e hu hv hw)
  exact ⟨Finite.of_injective _ inj,
    (Nat.card_le_card_of_injective f inj).trans (by simp)⟩

#print axioms norm_bound
end FourSelmer.Family.Residue

import RationalRoots
import Mathlib.Data.Set.Card

namespace FourSelmer.Family
open WeierstrassCurve.Affine
open WeierstrassCurve.Affine.Point
variable {d P M : ℚ}

theorem roots_four (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0) :
    {t : (curve d P M).toAffine.Point | (2:ℕ) • t = 0}.ncard = 4 := by
  have := elliptic hd hp hm hs
  have h (x : ℚ) (hx : x = 0 ∨ x = -(2*d*P) ∨ x = 2*d*M) : (curve d P M).toAffine.Nonsingular x 0 := by
    rw [← (curve d P M).toAffine.equation_iff_nonsingular,(curve d P M).toAffine.equation_iff,cubic]
    rcases hx with rfl|rfl|rfl <;> ring
  have a := h 0 (.inl rfl)
  have b := h (-(2*d*P)) (.inr (.inl rfl))
  have c := h (2*d*M) (.inr (.inr rfl))
  have h2 : 2*d*M ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hd) hm
  have h3 : -(2*d*P) ≠ 2*d*M := by
    intro he
    apply mul_ne_zero (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hd) hs
    linear_combination -he
  refine Set.ncard_eq_four.mpr ⟨0, Point.some _ _ a, Point.some _ _ b, Point.some _ _ c,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e; cases e
  · intro e; cases e
  · intro e; cases e
  · simp [hd,hp]
  · simp [Ne.symm h2]
  · simp [h3]
  · have hz {x : ℚ} (hh : (curve d P M).toAffine.Nonsingular x 0) : (2:ℕ) • Point.some x 0 hh = 0 := by
      rw [two_smul,add_self_of_Y_eq (by simp [negY,curve])]
    ext t
    simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · intro ht
      cases t with
      | zero => exact .inl rfl
      | some x y hh =>
        obtain ⟨rfl,hx⟩ := yzero hh ht
        rcases hx with rfl|rfl|rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
    · rintro (rfl|rfl|rfl|rfl)
      · rfl
      · exact hz a
      · exact hz b
      · exact hz c

theorem kummer_four {A : Type*} [AddCommGroup A] (k : (curve d P M).toAffine.Point →+ A)
    (hk : ∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x)
    (hd : d ≠ 0) (hp : P ≠ 0) (hm : M ≠ 0) (hs : P+M ≠ 0)
    (n0 : ¬ IsSquare (-4*d^2*P*M)) (np : ¬ IsSquare (-(2*d*P))) (ns : ¬ IsSquare (2*d*M)) :
    Nat.card (k '' {t | (2:ℕ) • t = 0}) = 4 := by
  have he : Set.InjOn k {t | (2:ℕ) • t = 0} := by
    intro x hx y hy hxy
    obtain ⟨q,hq⟩ := (hk (x-y)).mp (by rw [map_sub,hxy,sub_self])
    have := elliptic hd hp hm hs
    change 2 • x = 0 at hx
    change 2 • y = 0 at hy
    exact sub_eq_zero.mp (no_half n0 np ns _ q (by rw [nsmul_sub,hx,hy,sub_self]) hq)
  rw [Nat.card_coe_set_eq,he.ncard_image,roots_four hd hp hm hs]
#print axioms kummer_four
end FourSelmer.Family

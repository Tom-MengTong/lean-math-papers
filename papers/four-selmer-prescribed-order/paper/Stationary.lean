import CriticalUnits
import QuadraticPhase

/-! A stationary phase bound for unit sums over a local residue ring. -/

open Finset

namespace FourSelmer

variable {N : ℕ} [NeZero N]

noncomputable def unitSum (u v : ZMod N) : ℂ :=
  ∑ x : (ZMod N)ˣ, ZMod.stdAddChar (phase u v x)

private theorem ball_card {e : ℕ} (he : e ∣ N) (y : ZMod N) :
    #{x : (ZMod N)ˣ | (e : ZMod N) * ((x : ZMod N) - y) = 0} ≤ e := by
  refine le_trans ?_ (kernel_card_le he)
  apply card_le_card_of_injOn (fun x : (ZMod N)ˣ => (x : ZMod N) - y)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ z _ hxz
    exact Units.ext (sub_left_inj.mp hxz)

variable [IsLocalRing (ZMod N)]

/-- There are at most two critical classes, each of size at most e. -/
theorem critical_card {u v : ZMod N} {e : ℕ} (he : e ∣ N)
    (hu : IsUnit u) (h2 : IsUnit (2 : ZMod N)) :
    #{x : (ZMod N)ˣ | (e : ZMod N) * (u * (x : ZMod N)^2 - v) = 0} ≤ 2 * e := by
  let C := univ.filter fun x : (ZMod N)ˣ => (e : ZMod N) * (u * (x : ZMod N)^2 - v) = 0
  change C.card ≤ _
  by_cases h : C.Nonempty
  · obtain ⟨y, hy⟩ := h
    let ball := fun z : ZMod N =>
      univ.filter fun x : (ZMod N)ˣ => (e : ZMod N) * ((x : ZMod N) - z) = 0
    have hs : C ⊆ ball y ∪ ball (- (y : ZMod N)) := by
      intro x hx
      rcases two_signs hu h2 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 with h'|h'
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h'⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, by rwa [sub_neg_eq_add]⟩))
    rw [two_mul]
    exact (card_le_card hs).trans ((card_union_le _ _).trans
      (Nat.add_le_add (ball_card he _) (ball_card he _)))
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

/-- With d² dividing N, d³ a multiple of N, and d > 1, the critical
translation estimate gives the same constant for both exponent parities. -/
theorem stationary_bound {d : ℕ} (hsmall : 1 < d) (hdiv : d^2 ∣ N)
    (hcube : N ∣ d^3) (h2 : IsUnit (2 : ZMod N)) {u : ZMod N} (hu : IsUnit u)
    (v : ZMod N) : ‖unitSum u v‖ ≤ 2 * Real.sqrt N := by
  have hd : (d : ZMod N)^3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact hcube
  obtain ⟨r, hr⟩ := hdiv
  let e := d*r
  have hN : N = d*e := by unfold e; rw [hr, sq, mul_assoc]
  have hde : e ∣ N := ⟨d, hN.trans (mul_comm _ _)⟩
  have he0 : 0 < e := Nat.pos_of_mul_pos_left (hN ▸ NeZero.pos N)
  have he : (e : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt he0 (by rw [hN]; simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hsmall he0)
  let C := univ.filter fun x : (ZMod N)ˣ => (e : ZMod N) * (u * (x : ZMod N)^2 - v) = 0
  let T := fun x : (ZMod N)ˣ => ∑ t : ZMod N, ZMod.stdAddChar
      (phase u v x + (d : ZMod N)*deriv u v x*t + (d : ZMod N)^2*quad v x*t^2)
  have hsum : (∑ x : (ZMod N)ˣ, T x) = (N : ℂ) * unitSum u v := by
    unfold T
    rw [sum_comm]
    calc
      _ = ∑ _t : ZMod N, unitSum u v := by
        refine sum_congr rfl fun t _ => ?_
        refine Fintype.sum_equiv (translation hd t) _ _ fun x => ?_
        rw [phase_translation]
      _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hs : (∑ x ∈ C, T x) = (N : ℂ) * unitSum u v := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) hsum
    intro x _ hx
    apply quadratic_vanish _ _ _ (r : ZMod N)
    · have hz : (d : ZMod N)^2*r = 0 := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, ← hr, ZMod.natCast_self]
      rw [mul_right_comm, hz, zero_mul]
    · intro h
      apply hx
      refine mem_filter.mpr ⟨mem_univ _, (clear_deriv _ _ _ _).mp ?_⟩
      unfold e
      rw [Nat.cast_mul, mul_right_comm]
      exact h
  have hb : ∀ x ∈ C, ‖T x‖ ≤ (d : ℝ) * Real.sqrt N := by
    intro x hx
    have hv := critical_unit hu he x (mem_filter.mp hx).2
    exact quadratic_bound _ _ _ _ ⟨r, hr⟩ (h2.mul (hv.mul ((x⁻¹).isUnit.pow 3)))
  apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ) by exact_mod_cast NeZero.pos N)
  calc
    _ = ‖(N : ℂ) * unitSum u v‖ := by rw [norm_mul, Complex.norm_natCast]
    _ = ‖∑ x ∈ C, T x‖ := by rw [hs]
    _ ≤ ∑ x ∈ C, ‖T x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ C, ((d : ℝ) * Real.sqrt N) := sum_le_sum hb
    _ = (C.card : ℝ) * (d * Real.sqrt (N : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ)*e) * (d * Real.sqrt N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hC : C.card ≤ 2 * e := critical_card hde hu h2
      exact_mod_cast hC
    _ = N * (2 * Real.sqrt (N : ℝ)) := by
      have hN' : (N : ℝ) = d * (e : ℝ) := by exact_mod_cast hN
      rw [hN']
      ring

end FourSelmer

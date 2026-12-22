import PXReverse

/-! Identify the rank measured by the local formula. A power of four
is the group-theoretic event. Only the comparison to the pure path
uses the hypothesis excluding rational cyclic four-isogenies. -/
noncomputable section
open Filter CasselsRelations.Arith Classical FourSelmer.Twist FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

theorem exact_card (D : Flat W) : Nat.card (Tower.S W 2) = 2^sizeTwo W := by
  obtain ⟨P,h⟩ := (large D chosenPlaces).exists
  have q := count_exp ↥(meet (U:=Box P) (diag P) (locals D chosenPlaces P))
  rw [h.dimension] at q
  rw [Completions.sel_loc W chosenPlaces 2]
  exact h.card.trans q

theorem power (h : Full W) (d : ℤ) :
    Nat.card (Tower.S (family W d) 2) = 2 ^ measured W d 0 := by
  obtain ⟨e,a,b,r,_,_⟩ := choose_roots h
  have t : Roots (family W d) ((Twist.part d:ℚ)*e) ((Twist.part d:ℚ)*a) ((Twist.part d:ℚ)*b) :=
    scaled r (Int.cast_ne_zero.mpr (part_ne d))
  exact exact_card _ (t.basis (twisted h d))

def fourPower (d : ℤ) : Prop :=
  ∃ k : ℕ, Nat.card (Tower.S (family W d) 2) = 4^k

theorem power_iff (h : Full W) (d : ℤ) :
    fourPower W d ↔ (measured W d 0 : ZMod 2) = 0 := by
  rw [fourPower,power W h,ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨k,a⟩
    refine ⟨k,?_⟩
    apply (Nat.pow_right_inj (by decide : 1 < 2)).mp
    rw [a,pow_mul,show (2:ℕ)^2 = 4 by rfl]
  rintro ⟨k,a⟩
  exact ⟨k,by rw [a,pow_mul,show (2:ℕ)^2 = 4 by rfl]⟩

omit [W.IsElliptic] in
theorem same_size : Sieve.TwistInvariant (measured W) := by
  intro u i d j
  unfold measured family
  rw [Twist.same i j]

theorem at_zero (h : Good W) (d : ℤ) :
    (measured W d 0 : F) = (paths W d 0 : F) := by
  have t := good_family W h d
  have q : Nat.card (Tower.S (family W d) 2) = 2^(paths W d 0+2) :=
    (Tower.match_two _ (Twist.elementary _ ((noLine_iff _).mpr t.cyclic)) t.full).card
  rw [power W h.full d] at q
  rw [(Nat.pow_right_inj (by decide : 1 < 2)).mp q,Nat.cast_add,Nat.cast_ofNat,
    show (2:F) = 0 by decide,add_zero]

theorem reversing_smith (h : Good W) :
    ∃ B, Sieve.Level B ∧ Old.Outside W B ∧ Reflection.Reverses B (paths W) := by
  obtain ⟨B,L,u,t⟩ := reversing_level W h.full
  refine ⟨B,L,u,?_⟩
  intro m n a b i j k
  rw [←at_zero W h,←at_zero W h]
  exact t m n a b i j k

#print axioms power_iff
#print axioms reversing_smith
end FourSelmer.Signed

import RCGlobal

/-! At a place where A splits, two norm points of the same norm,
in the algebras of A and B respectively, yield a rational first
entry against B. The calculation does not require disjoint supports. -/
open Finset FourSelmer.NormGrid
open scoped Classical
noncomputable section
namespace FourSelmer.Place.Recip
variable {p A B : ℕ} [Fact p.Prime]

def delta (a : Point A) (c : Point B) : ℚ :=
  if a.x = c.x then (if a.x = 0 then 1 else a.x) else 2*(a.x-c.x)

lemma nonzero (a : Point A) (c : Point B) : delta a c ≠ 0 := by
  unfold delta
  split
  · split
    · exact one_ne_zero
    · assumption
  · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by assumption))

lemma norm_trivial {x b : ℚ_[p]} (hx : x ≠ 0) (hb : b ≠ 0)
    (z w : ℚ_[p]) (he : x = z^2 - b*w^2) : H p x b = 1 := by
  have h := (TauCeti.hilbertSymbol_eq_one_iff (Units.mk0 b hb) (Units.mk0 x hx)).mpr ⟨z,w,he⟩
  rw [H_comm,H_nonzero hb hx,h]
  simp

lemma exchange (a : Point A) (c : Point B) (h : a.N = c.N) {r : ℚ_[p]} (hr : r^2 = A) :
    (a.val r - c.x)^2 - B*(c.y:ℚ_[p])^2 =
      a.val r * (2*((a.x:ℚ_[p])-c.x)) := by
  have hn : (a.x:ℚ_[p])^2 - A*(a.y:ℚ_[p])^2 =
      (c.x:ℚ_[p])^2 - B*(c.y:ℚ_[p])^2 := by
    simpa only [Point.N,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using
      congrArg (fun t : ℚ => (t:ℚ_[p])) h
  unfold Point.val
  linear_combination (a.y:ℚ_[p])^2 * hr - hn

theorem rationalize (a : Point A) (c : Point B) (h : a.N = c.N)
    (hB : B ≠ 0) {r : ℚ_[p]} (hr : r^2 = A) :
    H p (a.val r) B = H p (delta a c) B := by
  have he := exchange a c h hr
  have hn := a.val_ne hr
  have hb : (B:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hB
  have hd : (delta a c:ℚ_[p]) ≠ 0 := by exact_mod_cast nonzero a c
  by_cases e : a.x = c.x
  · rw [← e,sub_self,mul_zero,mul_zero] at he
    by_cases hy : c.y = 0
    · rw [hy,Rat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
      have ho := sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)
      have hx : a.x ≠ 0 := fun ex => hn (ho.trans (by simp [ex]))
      rw [delta,ite_eq_left e,ite_eq_right hx,ho]
    have sqB : IsSquare (B:ℚ_[p]) := by
      have hy' : (c.y:ℚ_[p]) ≠ 0 := by exact_mod_cast hy
      refine ⟨(a.val r-a.x)/c.y,?_⟩
      rw [←sq,div_pow,sub_eq_zero.mp he,mul_div_cancel_right₀ _ (pow_ne_zero _ hy')]
    rw [H_square_right hn hb sqB,H_square_right hd hb sqB]
  have eq : a.val r * (delta a c:ℚ_[p]) = (a.val r - c.x)^2 - B*(c.y:ℚ_[p])^2 := by
    rw [delta,ite_eq_right e,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,he]
  have g := norm_trivial (mul_ne_zero hn hd) hb _ _ eq
  rw [H_mul] at g
  calc
    _ = H p (a.val r) B * (H p (delta a c) B * H p (delta a c) B) := by
      rw [H_self hd hb,mul_one]
    _ = _ := by rw [←mul_assoc,g,one_mul]

#print axioms rationalize
end FourSelmer.Place.Recip

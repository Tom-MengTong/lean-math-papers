import ShortLattice

/-! A small value divisible by the entire determinant must vanish.
The nonsquare condition forces a nonzero last coordinate. -/
namespace FourSelmer.Short
variable {A U : ℕ} {x y z : ℤ}

lemma divisor_zero {m v : ℤ} (h : m ∣ v) (h1 : -m < v) (h2 : v < m) : v = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)

lemma nonzero_z (hn : ¬IsSquare A) (hv : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (he : x^2-(A:ℤ)*y^2 = (U:ℤ)*z^2) : z ≠ 0 := by
  intro hz
  subst z
  simp only [ne_eq,not_true_eq_false,or_false] at hv
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_eq_zero] at he
  have hy : y ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at he
    exact hv.elim (fun a => a (eq_zero_of_pow_eq_zero he)) (fun a => a h)
  have hq : (x:ℚ)^2=(A:ℚ)*y^2 := by exact_mod_cast he
  have hq' : (x:ℚ)/y*((x:ℚ)/y) = A := by
    rw [←sq,div_pow,hq]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast hy : (y:ℚ) ≠ 0))
  have h := (Rat.exists_mul_self _).mp ⟨_,hq'⟩
  rw [Rat.sqrt_natCast] at h
  exact hn ⟨Nat.sqrt A,by exact_mod_cast h.symm⟩

structure Raw (d : Local A U) where
  x : ℤ
  y : ℤ
  z : ℕ
  hz : 0 < z
  eq : x^2-(A:ℤ)*y^2 = (U:ℤ)*(z:ℤ)^2
  small : x^2 < 2*(A:ℤ)*U
  branch : ∀ p ∈ U.primeFactors, (x : ZMod p) = d.r p * (y:ZMod p)

namespace Local
variable (d : Local A U)

theorem raw : Nonempty (Raw d) := by
  have ha := Nat.pos_of_ne_zero d.freeA.ne_zero
  have hu := Nat.pos_of_ne_zero d.freeU.ne_zero
  obtain ⟨C,D,H⟩ := d.lattice
  obtain ⟨x,y,z,hv,hd,hx,hy⟩ := vector ha hu C D
  obtain ⟨he,hb⟩ := H x y z hd
  have ha' := mul_nonneg (Int.natCast_nonneg A) (sq_nonneg y)
  have hu' := mul_nonneg (Int.natCast_nonneg U) (sq_nonneg z)
  have heq := sub_eq_zero.mp (divisor_zero he (by linarith [sq_nonneg x]) (by linarith))
  have hn := nonzero_z d.ns hv heq
  rcases lt_or_gt_of_ne hn with h|h
  · refine ⟨⟨-x,-y,(-z).toNat,by omega,?_,by rwa [neg_sq],?_⟩⟩
    · rw [Int.toNat_of_nonneg (by omega : 0 ≤ -z),neg_sq,neg_sq,neg_sq,heq]
    · intro p hp
      rw [Int.cast_neg,Int.cast_neg,hb p hp,mul_neg]
  · exact ⟨⟨x,y,z.toNat,by omega,by rwa [Int.toNat_of_nonneg h.le],hx,hb⟩⟩
end Local

lemma side_bounds
    (he : x^2-(A:ℤ)*y^2 = (U:ℤ)*z^2) (hx : x^2 < 2*(A:ℤ)*U) :
    y^2 < 2*(U:ℤ) ∧ z^2 < 2*(A:ℤ) := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg A)
    linarith [mul_nonneg (Int.natCast_nonneg U) (sq_nonneg z)]
  · apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg U)
    linarith [mul_nonneg (Int.natCast_nonneg A) (sq_nonneg y)]

#print axioms Local.raw
end FourSelmer.Short

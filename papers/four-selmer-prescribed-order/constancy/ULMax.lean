import RCSide

/-! Compare leading factors in two factorizations with the same
sum and equal norms of products. At a ramified target the larger
factor is unique. No integrality is assumed on the local point. -/
noncomputable section
namespace FourSelmer.Place.Constancy
variable {p : ℕ} [Fact p.Prime] {x y z w b : ℚ_[p]}

lemma equal_of_product (hb : b ≠ 0) (hy : y ≠ 0)
    (eq : H p x b * H p y b = 1) : H p x b = H p y b := by
  calc
    _ = H p x b * (H p y b * H p y b) := by rw [H_self hy hb,mul_one]
    _ = _ := by rw [←mul_assoc,eq,one_mul]

lemma quotient_eq (hb : b ≠ 0) (hy : y ≠ 0) (eq : H p (x/y) b = 1) :
    H p x b = H p y b := by
  rw [H_div _ hy hb] at eq
  exact equal_of_product hb hy eq

lemma close (hp : p ≠ 2) (hb : b ≠ 0) (e : ‖y‖ < ‖x‖) :
    H p (x+y) b = H p x b := by
  have hx := (norm_nonneg _).trans_lt e
  have hn := norm_pos_iff.mp hx
  have hu : ‖(x+y)/x‖ = 1 := by
    rw [norm_div,Padic.add_eq_max_of_ne e.ne',max_eq_left e.le,div_self hx.ne']
  apply quotient_eq hb hn
  obtain ⟨u,he⟩ := integral hu.le
  have h : PadicInt.toZMod u = PadicInt.toZMod (1:ℤ_[p]) := by
    by_contra n
    have hs := unit_sub n
    rw [he,PadicInt.coe_one,show (x+y)/x-1 = y/x by field_simp; ring,norm_div] at hs
    exact (div_lt_one hx).mpr e |>.ne hs
  rw [←he,same_class hp (unit_red (he.symm ▸ hu)) h hb,PadicInt.coe_one]
  exact H_square_left one_ne_zero hb IsSquare.one

lemma large_le (a : ‖y‖ ≤ ‖x‖) (c : ‖w‖ ≤ ‖z‖) (e : x+y = z+w)
    (f : ‖x*y‖ = ‖z*w‖) : ‖x‖ ≤ ‖z‖ := by
  rcases a.eq_or_lt with t|t
  · rw [norm_mul,norm_mul,t] at f
    nlinarith [norm_nonneg x,norm_nonneg z]
  have u := Padic.nonarchimedean z w
  rwa [←e,Padic.add_eq_max_of_ne t.ne',max_eq_left a,max_eq_left c] at u

lemma large (hp : p ≠ 2) (hb : b ≠ 0) (hz : z ≠ 0)
    (a : ‖y‖ ≤ ‖x‖) (c : ‖w‖ ≤ ‖z‖) (e : x+y = z+w)
    (f : ‖x*y‖ = ‖z*w‖) (h : ‖b‖ = 1 ∨ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖) :
    H p x b = H p z b := by
  rcases h with u|⟨u,v⟩
  · have t := le_antisymm (large_le a c e f) (large_le c a e.symm f.symm)
    apply quotient_eq hb hz
    exact atm_units hp (by rw [norm_div,t,div_self (norm_ne_zero_iff.mpr hz)]) u
  rw [← close hp hb u,e,close hp hb v]

lemma strict_of_ram {A : ℕ} {d t : ℚ_[p]} (hf : Squarefree A) (hd : p ∣ A)
    (hu : ‖d/A‖ = 1) (hn : x ≠ 0) (le : ‖y‖ ≤ ‖x‖) (he : x*y = d*t^2) :
    ‖y‖ < ‖x‖ := by
  refine le.lt_of_ne ?_
  intro eq
  have ht : t ≠ 0 := by
    rintro rfl
    have hy : y ≠ 0 := norm_ne_zero_iff.mp (eq.trans_ne (norm_ne_zero_iff.mpr hn))
    exact mul_ne_zero hn hy (by rw [he]; simp)
  have hA : (A:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hf.ne_zero
  have h : (y/t)^2 = A*((d/A)*(y/x)) := by
    field_simp
    linear_combination y * he
  apply ram_no_unit hf hd h
  rw [norm_mul,hu,norm_div,eq,div_self (norm_ne_zero_iff.mpr hn),one_mul]

#print axioms large
#print axioms strict_of_ram
end FourSelmer.Place.Constancy

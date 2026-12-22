import PolarFactor

/-! Evaluate the comparison integer at the moving prime. Both signs
of the final coordinate are available, and at least one choice avoids
a zero polar factor. -/
namespace FourSelmer.Short.Polar
variable {A U q : ℕ} {d d' : Local A U} (a : Reduced d) (b : Reduced d')
  {s : ℤ} {δ : ZMod q}

def plus (δ : ZMod q) := (a.x:ZMod q) + δ*a.y
def minus (δ : ZMod q) := (a.x:ZMod q) - δ*a.y
lemma norm (hr : δ^2 = A) :
    plus a δ * minus a δ = (U:ZMod q) * a.z^2 := by
  rw [plus,minus,←sq_sub_sq,mul_pow,hr,a.norm_mod]

lemma product (hr : δ^2 = A) (hs : s^2 = 1) :
    2*(L a b s : ZMod q) * plus a δ * plus b δ =
      (U:ZMod q) * (plus a δ * ((s:ZMod q)*b.z) - plus b δ*a.z)^2 := by
  have he : 2*((X a b:ZMod q)-(Y a b:ZMod q)) =
      plus a δ*minus b δ + plus b δ*minus a δ := by
    simp only [X,Y,Int.cast_mul,Int.cast_natCast,plus,minus]
    rw [←hr]
    ring
  have hz : (Z a b s:ZMod q) = (U:ZMod q)*a.z*((s:ZMod q)*b.z) := by
    simp only [Z,Int.cast_mul,Int.cast_natCast]
  have ht : plus b δ * minus b δ = (U:ZMod q)*((s:ZMod q)*b.z)^2 := by
    rw [norm b hr,mul_pow,←Int.cast_pow,hs,Int.cast_one,one_mul]
  rw [L,Int.cast_sub,Int.cast_sub,mul_sub,he,hz]
  calc
    _ = plus a δ^2 * (plus b δ * minus b δ) + plus b δ^2 * (plus a δ * minus a δ) -
        2*(U:ZMod q)*a.z*((s:ZMod q)*b.z)*plus a δ*plus b δ := by ring
    _ = _ := by rw [ht,norm a hr]; ring

variable [Fact q.Prime]
lemma choose_sign (h2 : (2:ZMod q) ≠ 0) (hu : (U:ZMod q) ≠ 0)
    (ha : (a.z:ZMod q) ≠ 0) (hb : (b.z:ZMod q) ≠ 0) :
    ∃ s : ℤ, s^2=1 ∧ (L a b s:ZMod q) ≠ 0 := by
  by_cases h : (L a b 1:ZMod q) = 0
  · refine ⟨-1,by norm_num,?_⟩
    intro h'
    have he : (2:ZMod q)*U*a.z*b.z = (L a b (-1):ZMod q) - (L a b 1:ZMod q) := by
      simp only [L,Z,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast]
      ring
    rw [h,h',sub_zero] at he
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hu) ha) hb he
  · exact ⟨1,by norm_num,h⟩

lemma plus_ne (hr : δ^2 = A) (hu : (U:ZMod q) ≠ 0) (ha : (a.z:ZMod q) ≠ 0) :
    plus a δ ≠ 0 := by
  have he := norm a hr
  exact left_ne_zero_of_mul (he.symm ▸ mul_ne_zero hu (pow_ne_zero 2 ha))

theorem compare (hr : δ^2 = A) (h2 : (2:ZMod q) ≠ 0) (hu : (U:ZMod q) ≠ 0)
    (ha : (a.z:ZMod q) ≠ 0) (hb : (b.z:ZMod q) ≠ 0) :
    ∃ (s : ℤ) (t : ZMod q), s^2 = 1 ∧ (L a b s : ZMod q) ≠ 0 ∧ t ≠ 0 ∧
      2*(L a b s:ZMod q) * plus a δ * plus b δ = (U:ZMod q)*t^2 := by
  obtain ⟨s,hs,hl⟩ := choose_sign a b h2 hu ha hb
  have h := product a b hr hs
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hl) (plus_ne a hr hu ha)) (plus_ne b hr hu hb)
  rw [h] at hne
  exact ⟨s,_,hs,hl,fun ht => hne (by rw [ht]; ring),h⟩

#print axioms compare
end FourSelmer.Short.Polar

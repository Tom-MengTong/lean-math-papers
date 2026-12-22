import ShortRaw

/-! Remove the content and track the exceptional primes exactly. -/
namespace FourSelmer.Short
variable {A U : ℕ}

structure Reduced (d : Local A U) where
  x : ℤ
  y : ℤ
  z : ℕ
  pos : 0 < z
  prim : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → ¬p ∣ z
  eq : x^2-(A:ℤ)*y^2 = (U:ℤ)*(z:ℤ)^2

structure Primitive (d : Local A U) extends Reduced d where
  g : ℕ
  gp : 0 < g
  xb : x^2 < 2*(A:ℤ)*U
  yb : y^2 < 2*(U:ℤ)
  zb : z^2 < 2*A
  gb : g^2 < 2*A
  branch : ∀ p ∈ U.primeFactors, ¬ p ∣ g → (x : ZMod p) = d.r p * (y:ZMod p)

theorem remove_content (d : Local A U) (u v : ℤ) (w : ℕ) (hw : 0 < w)
    (eq : u^2-(A:ℤ)*v^2 = (U:ℤ)*(w:ℤ)^2) :
    ∃ (g : ℕ) (r : Reduced d), 0 < g ∧ u = g*r.x ∧ v = g*r.y ∧ w = g*r.z := by
  let g := Nat.gcd w (Nat.gcd u.natAbs v.natAbs)
  have gz : g ∣ w := Nat.gcd_dvd_left _ _
  have hg := Nat.pos_of_dvd_of_pos gz hw
  have gx : (g:ℤ) ∣ u := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right w _).trans (Nat.gcd_dvd_left _ _))
  have gy : (g:ℤ) ∣ v := Int.natCast_dvd.mpr
    ((Nat.gcd_dvd_right w _).trans (Nat.gcd_dvd_right _ _))
  obtain ⟨x,hx⟩ := gx
  obtain ⟨y,hy⟩ := gy
  obtain ⟨z,hz⟩ := gz
  have hp := hw
  rw [hz] at hp
  have zp := Nat.pos_of_mul_pos_left hp
  have he : x^2-(A:ℤ)*y^2 = (U:ℤ)*(z:ℤ)^2 := by
    have he := eq
    rw [hx,hy,hz,Nat.cast_mul] at he
    apply mul_left_cancel₀ (show (g:ℤ)^2 ≠ 0 by positivity)
    linarith
  have hprim : ∀ p : ℕ, p.Prime → (p:ℤ) ∣ x → (p:ℤ) ∣ y → ¬p ∣ z := by
    intro p pp px py pz
    have h : g*p ∣ g := by
      change g*p ∣ Nat.gcd w (Nat.gcd u.natAbs v.natAbs)
      rw [hz,hx,hy,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
      exact Nat.dvd_gcd (mul_dvd_mul_left _ pz)
        (Nat.dvd_gcd (mul_dvd_mul_left _ (Int.natCast_dvd.mp px))
          (mul_dvd_mul_left _ (Int.natCast_dvd.mp py)))
    exact pp.not_dvd_one (Nat.dvd_of_mul_dvd_mul_left hg (by rwa [mul_one]))
  exact ⟨g,⟨x,y,z,zp,hprim,he⟩,hg,hx,hy,hz⟩

theorem Raw.primitive {d : Local A U} (a : Raw d) : Nonempty (Primitive d) := by
  obtain ⟨g,r,hg,hx,hy,hz⟩ := remove_content d a.x a.y a.z a.hz a.eq
  have hm : r.x^2 < 2*(A:ℤ)*U := by
    have h := a.small
    rw [hx,mul_pow] at h
    exact lt_of_le_of_lt (le_mul_of_one_le_left (sq_nonneg r.x)
      (one_le_pow₀ (show 1 ≤ (g:ℤ) by omega))) h
  have hgz : g^2 < 2*A := by
    have hb : a.z^2 < 2*A := by exact_mod_cast (side_bounds a.eq a.small).2
    exact (Nat.pow_le_pow_left (Nat.le_of_dvd a.hz ⟨r.z,hz⟩) _).trans_lt hb
  refine ⟨⟨r,g,hg,hm,(side_bounds r.eq hm).1,
    by exact_mod_cast (side_bounds r.eq hm).2,hgz,?_⟩⟩
  intro p hpu hpg
  have hp := Nat.prime_of_mem_primeFactors hpu
  have hi : IsUnit (g:ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr
      (hp.coprime_iff_not_dvd.mpr hpg).symm
  have hb := a.branch p hpu
  rw [hx,hy,Int.cast_mul,Int.cast_mul,Int.cast_natCast,mul_left_comm (d.r p)] at hb
  exact hi.mul_right_inj.mp hb

theorem Local.solution (d : Local A U) : Nonempty (Primitive d) := d.raw.elim Raw.primitive

#print axioms Local.solution
end FourSelmer.Short

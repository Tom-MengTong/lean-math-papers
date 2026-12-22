import NXPart

/-! Signed squarefree integers represent exactly the squareclasses
of the nonzero rationals. -/
noncomputable section
namespace FourSelmer.Twist

lemma rat_part {d : ℤ} (h : d≠0) :
    ∃ u : ℚ, u≠0 ∧ (d:ℚ) = u^2*(part d:ℚ) := by
  obtain ⟨n,p,t⟩ := factor h
  refine ⟨n,Nat.cast_ne_zero.mpr p.ne',?_⟩
  exact_mod_cast t

lemma cross {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) {q : ℚ}
    (t : (x:ℚ) = q^2*y) : part x = part y := by
  have v : q ≠ 0 := by
    rintro rfl
    simp [hx] at t
  have p : (q.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have l : (q.den:ℚ)^2*x=(q.num:ℚ)^2*y := by
    have b : q*q.den=q.num := (div_eq_iff p).mp (Rat.num_div_den q) |>.symm
    rw [t,←b]
    ring
  have n : (q.den:ℤ)^2*x=(q.num.natAbs:ℤ)^2*y := by
    rw [Int.natCast_natAbs,sq_abs]
    exact_mod_cast l
  rw [←same q.den_pos hx,n,same (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr v)) hy]

theorem part_eq_iff {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    part x = part y ↔ IsSquare ((x:ℚ)/y) := by
  have p : (y:ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  rw [isSquare_iff_exists_sq]
  constructor
  · intro f
    obtain ⟨u,_,h⟩ := rat_part hx
    obtain ⟨v,t,g⟩ := rat_part hy
    refine ⟨u/v,(div_eq_iff p).mpr ?_⟩
    rw [h,g,f]
    field_simp
  · rintro ⟨q,h⟩
    exact cross hx hy ((div_eq_iff p).mp h)

theorem representative (q : ℚ) (h : q ≠ 0) :
    ∃! d : ℤ, Squarefree d ∧ IsSquare (q/d) := by
  let z : ℤ := q.num * (q.den:ℤ)
  have v : z ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr h) (Int.natCast_ne_zero.mpr q.den_ne_zero)
  have f : (z:ℚ) = q*(q.den:ℚ)^2 := by
    have b := (div_eq_iff (Nat.cast_ne_zero.mpr q.den_ne_zero : (q.den:ℚ)≠0)).mp
      (Rat.num_div_den q)
    simp only [z,Int.cast_mul,Int.cast_natCast,b]
    ring
  obtain ⟨u,_,a⟩ := rat_part v
  have j : IsSquare (q/(part z:ℚ)) := by
    have s : (part z:ℚ) ≠ 0 := Int.cast_ne_zero.mpr (part_ne _)
    have r : (q.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    refine (isSquare_iff_exists_sq _).mpr ⟨u/q.den,?_⟩
    field_simp
    linarith [f.symm.trans a]
  refine ⟨part z, ⟨part_free _,j⟩,?_⟩
  rintro e ⟨he,b⟩
  have s := b.div j
  rw [div_div_div_cancel_left₀ _ _ h, ←part_eq_iff (part_ne _) he.ne_zero,
    part_id (part_free _),part_id he] at s
  exact s.symm

#print axioms part_eq_iff
#print axioms representative
end FourSelmer.Twist

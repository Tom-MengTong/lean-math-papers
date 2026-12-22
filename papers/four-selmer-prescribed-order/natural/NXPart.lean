import NQIntegers

/-! Each signed integer labels the same twist as its unique signed
squarefree part. At the omitted index zero use 1 to make the family total. -/
noncomputable section
namespace FourSelmer.Twist

theorem split_integer {d : ℤ} (h : d ≠ 0) :
    ∃ r : ℤ, Squarefree r ∧ ∃ u : ℕ, 0<u ∧ d=(u:ℤ)^2*r := by
  obtain ⟨u,a,t,g⟩ := exists_sq_mul_squarefree d.natAbs
  have hu : 0 < u := Nat.pos_of_ne_zero (fun f => by
    have b := Int.natAbs_pos.mpr h
    rw [← t,f] at b
    simp at b)
  refine ⟨d.sign * a,?_,u,hu,?_⟩
  · rwa [←Int.squarefree_natAbs,Int.natAbs_mul,Int.natAbs_sign,ite_eq_right h,
      Int.natAbs_natCast,one_mul]
  calc
    d = d.sign * d.natAbs := (Int.sign_mul_natAbs d).symm
    _ = _ := by rw [← t,Nat.cast_mul,Nat.cast_pow]; ring

def part (d : ℤ) := if h : d ≠ 0 then (split_integer h).choose else (1:ℤ)

lemma part_free (d : ℤ) : Squarefree (part d) := by
  unfold part
  split
  · exact (split_integer ‹_›).choose_spec.1
  exact squarefree_one

lemma part_ne (d : ℤ) : part d ≠ 0 := (part_free d).ne_zero

lemma factor {d : ℤ} (h : d≠0) : ∃ u : ℕ, 0<u ∧ d=(u:ℤ)^2*part d := by
  rw [part,dite_eq_left h]
  exact (split_integer h).choose_spec.2

theorem part_unique {d r : ℤ} {u : ℕ} (t : 0<u) (g : Squarefree r)
    (p : d = (u:ℤ)^2*r) : part d = r := by
  have h : d ≠ 0 := p.symm ▸ mul_ne_zero
    (pow_ne_zero 2 (Int.natCast_ne_zero.mpr t.ne')) g.ne_zero
  obtain ⟨v,s,e⟩ := factor h
  have y := e.symm.trans p
  have z := congrArg Int.natAbs y
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at z
  have a := (Sieve.unique s t (Int.squarefree_natAbs.mpr (part_free d))
    (Int.squarefree_natAbs.mpr g) z).1
  rw [a] at y
  exact mul_left_cancel₀ (pow_ne_zero 2 (Int.natCast_ne_zero.mpr t.ne')) y

@[simp] lemma part_id {d : ℤ} (p : Squarefree d) : part d = d :=
  part_unique (by decide : 0<(1:ℕ)) p (by simp)

theorem same {u : ℕ} (hu : 0<u) {d : ℤ} (h : d ≠ 0) :
    part ((u:ℤ)^2*d) = part d := by
  obtain ⟨v,p,e⟩ := factor h
  exact part_unique (mul_pos hu p) (part_free d) (by
    conv_lhs => rw [e]
    rw [Nat.cast_mul,mul_pow,mul_assoc])

#print axioms same
end FourSelmer.Twist

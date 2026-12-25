import LocalSigns.Statements

/-!
# Sanity checks for the definitions in `Statements.lean`

Small closed computations, to check that the transcribed definitions mean what they should.
-/

namespace LocalSigns

private lemma fact2_2 : Nat.factorization 2 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
private lemma fact4_2 : Nat.factorization 4 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp

/-- `(5/2) = -1`, since `5 ≡ -3 mod 8`. -/
example : kronecker 5 2 = -1 := by
  simp [kronecker, fact2_2]
  decide

/-- `(-7/2) = 1`, since `-7 ≡ 1 mod 8`. -/
example : kronecker (-7) 2 = 1 := by
  simp [kronecker, fact2_2]
  decide

/-- `(8/n) = 0` for even `n`. -/
example : kronecker 8 2 = 0 := by
  simp [kronecker, fact2_2]

/-- `(8/3) = (2/3) = -1`. -/
example : kronecker 8 3 = -1 := by
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd]
  norm_num [jacobiSym]

/-- `(-3/4) = (-3/2)² = 1`. -/
example : kronecker (-3) 4 = 1 := by
  simp [kronecker, fact4_2]
  decide

/-- Fundamental discriminants: `-4`, `5`, `-8`, `-3`, `12` are; `4`, `9`, `1`, `-12` are not. -/
example : IsFundamentalDiscriminant (-4) := by
  refine ⟨by norm_num, Or.inr ⟨-1, by norm_num, by norm_num, by simp⟩⟩

example : IsFundamentalDiscriminant 5 := by
  exact ⟨by norm_num, Or.inl ⟨by norm_num,
    (Int.prime_iff_natAbs_prime (k := 5) |>.2 (by norm_num)).squarefree⟩⟩

example : IsFundamentalDiscriminant (-8) := by
  exact ⟨by norm_num, Or.inr ⟨-2, by norm_num, by norm_num,
    (Int.prime_iff_natAbs_prime (k := -2) |>.2 (by norm_num)).squarefree⟩⟩

example : ¬ IsFundamentalDiscriminant 4 := by
  rintro ⟨-, ⟨h, -⟩ | ⟨m, hm, hm4, -⟩⟩
  · norm_num at h
  · have : m = 1 := by omega
    subst this
    norm_num at hm4

example : ¬ IsFundamentalDiscriminant 1 := fun h => h.1 rfl

example : ¬ IsFundamentalDiscriminant 9 := by
  rintro ⟨-, ⟨-, h⟩ | ⟨m, hm, -⟩⟩
  · have := Int.isUnit_iff.1 (h 3 ⟨1, by norm_num⟩)
    omega
  · omega

/-- The prime sample at `X = 10` is `{11, 13, 17, 19}`. -/
example : (Sample.prime 1 0 one_pos (by norm_num)).points 10 = {11, 13, 17, 19} := by
  have h20 : ⌊(2 : ℝ) * 10⌋ = 20 := by norm_num
  ext P
  simp only [Sample.points, h20, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  have e1 : ((10 : ℝ) < P) ↔ (10 : ℤ) < P := by exact_mod_cast Iff.rfl
  have e2 : ((P : ℝ) ≤ 2 * 10) ↔ P ≤ 20 := by
    constructor <;> intro h
    · exact_mod_cast (by linarith : (P : ℝ) ≤ 20)
    · have : (P : ℝ) ≤ 20 := by exact_mod_cast h
      linarith
  rw [e1, e2]
  constructor
  · rintro ⟨⟨h0, h1⟩, hp, h2, h3, -⟩
    interval_cases P <;> revert hp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

/-! Checks on the character samples. -/

/-- `(-4/3) = -1`, `(-4/5) = 1`, `(12/5) = (2/5) = -1`, `(-8/3) = 1`, `(5/4) = 1`. -/
example : kronecker (-4) 3 = -1 := by
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd]; norm_num [jacobiSym]
example : kronecker (-4) 5 = 1 := by
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd]; norm_num [jacobiSym]
example : kronecker 12 5 = -1 := by
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd]; norm_num [jacobiSym]
example : kronecker (-8) 3 = 1 := by
  simp [kronecker, Nat.factorization_eq_zero_of_not_dvd]; norm_num [jacobiSym]

-- prime-sample character: (2/7) = 1, (3/7) = -1
example : (Sample.prime 1 0 one_pos (by norm_num)).char 7 2 = 1 := by
  simp [Sample.char]; norm_num [jacobiSym]
example : (Sample.prime 1 0 one_pos (by norm_num)).char 7 3 = -1 := by
  simp [Sample.char]; norm_num [jacobiSym]

-- fundamental discriminants
example : IsFundamentalDiscriminant (-3) :=
  ⟨by norm_num, Or.inl ⟨by norm_num, (Int.prime_iff_natAbs_prime (k := -3) |>.2 (by norm_num)).squarefree⟩⟩
example : IsFundamentalDiscriminant 12 :=
  ⟨by norm_num, Or.inr ⟨3, by norm_num, by norm_num,
    (Int.prime_iff_natAbs_prime (k := 3) |>.2 (by norm_num)).squarefree⟩⟩
example : ¬ IsFundamentalDiscriminant (-12) := by
  rintro ⟨-, ⟨h, -⟩ | ⟨m, hm, hm4, -⟩⟩
  · norm_num at h
  · have : m = -3 := by omega
    subst this; norm_num at hm4

-- residue class: primes 10 < P ≤ 20 with P ≡ 3 mod 4 are 11, 19
example : (Sample.prime 4 3 (by norm_num) (by norm_num)).points 10 = {11, 19} := by
  have h20 : ⌊(2 : ℝ) * 10⌋ = 20 := by norm_num
  ext P
  simp only [Sample.points, h20, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]
  have e1 : ((10 : ℝ) < P) ↔ (10 : ℤ) < P := by exact_mod_cast Iff.rfl
  have e2 : ((P : ℝ) ≤ 2 * 10) ↔ P ≤ 20 := by
    constructor <;> intro h
    · exact_mod_cast (by linarith : (P : ℝ) ≤ 20)
    · have : (P : ℝ) ≤ 20 := by exact_mod_cast h
      linarith
  rw [e1, e2]
  constructor
  · rintro ⟨⟨h0, h1⟩, hp, h2, h3, h4⟩
    interval_cases P <;> revert hp h4 <;> norm_num
  · rintro (rfl | rfl) <;> norm_num

end LocalSigns

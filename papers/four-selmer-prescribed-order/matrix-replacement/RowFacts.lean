import RowJoint

/-! From affine rows and the support of the slope and offset: all
the primality, coprimality, small factor count and scale hypotheses.
The offset may depend on X. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
variable {n h j : ℕ} {X F : ℝ} {B Q P S : Finset ℕ} {y : Part (n+1) h}
  {l k : ℤ} {g : Gate Q l k} {s : Sources g y}

structure Supported (B : Finset ℕ) (l k : ℤ) (F X : ℝ) : Prop where
  hk : k ≠ 0
  hlb : (l.natAbs:ℝ) ≤ F
  hkb : (k.natAbs:ℝ) ≤ F*X
  supp : ∀ r : ℕ, r.Prime → r ∣ l.natAbs*k.natAbs → r ∣ 8 * ∏ b ∈ B, b

lemma Supported.co (u : Supported B l k F X) {m : ℕ}
    (hc : Nat.Coprime m (8 * ∏ b ∈ B, b)) :
    Nat.Coprime l.natAbs m ∧ Nat.Coprime k.natAbs m := by
  apply Nat.coprime_mul_iff_left.mp
  apply Nat.coprime_of_dvd
  intro r hr hd he
  exact hr.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left he hc) (u.supp r hr hd)

lemma Supported.pool (u : Supported B l k F X)
    [NeZero (8 * ∏ b ∈ B, b)]
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (g : Gate Q l k) : g.Clean ∧ ∀ q ∈ Q, symbol q (-1) = 1 := by
  subst Q
  let M := 8 * ∏ b ∈ B, b
  have hq (q : ℕ) (hq : q ∈ window (classes M B) h) :
      q.Prime ∧ q % 4 = 1 ∧ Nat.Coprime k.natAbs q := by
    obtain ⟨hp,_,_,hd⟩ := (mem_primePool _ _ _ _).mp hq
    have c := classes_allowed (M:=M) (dvd_mul_right _ _) B
    exact ⟨hp,c.mod4 q hd,(u.co ((ZMod.isUnit_iff_coprime q M).mp (c.units _ hd))).2⟩
  refine ⟨⟨fun q he => (hq q he).1,?_,?_⟩,?_⟩
  · intro q he
    obtain ⟨hp,h4,_⟩ := hq q he
    let _ : Fact q.Prime := ⟨hp⟩
    have c := (ZMod.isUnit_iff_coprime 2 q).mpr
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)))
    simpa using c.ne_zero
  · intro q he _
    let _ : Fact q.Prime := ⟨(hq q he).1⟩
    exact (cast_unit (hq q he).2.2).ne_zero
  · intro q he
    have h4 := (hq q he).2.1
    rw [symbol,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)),
      ZMod.χ₄_nat_one_mod_four h4,Int.cast_one]

lemma count_rows (r : Range X F h j) (ha : AffineSample B P l k F X)
    (hs : S ⊆ P) : (S.card:ℝ) ≤ F*X := by
  have ht : S ⊆ Ioc 0 ⌊F*X⌋₊ := fun p hp =>
    mem_Ioc.mpr ⟨(ha.primes p (hs hp)).pos,Nat.le_floor (ha.cutoffP p (hs hp))⟩
  have hc := card_le_card ht
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le
    (mul_nonneg (zero_le_one.trans r.hf) (zero_le_one.trans r.hx)))

lemma few_factors {m : ℕ} (f : Factors m (y.1.val+1)) :
    (m.primeFactors.card:ℝ) ≤ √(h:ℝ) := by
  rw [← f.full,card_image_of_injective _ f.s.injective,card_univ,Fintype.card_fin]
  exact (Nat.cast_le.mpr y.1.isLt).trans
    (Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' h))

structure Listed (s : Sources g y) where
  size : ((labels s.trace).card:ℝ) ≤ cap h 171
  fac : ∀ p ∈ s.S, Factors (affineValue l k p) (y.1.val+1)
  col : ∀ p (hp : p ∈ s.S), s.col p = (fac p hp).col

def Listed.rows (d : Listed s) (r : Range X F h j) (ha : AffineSample B P l k F X)
    (hs : s.S ⊆ P) : Rows s.trace g (fun p q => s.W p q * s.Y p q) (F*X) where
  size := count_rows r ha hs
  labels_le := d.size
  m := affineValue l k
  eq p hp := Int.toNat_of_nonneg (ha.positive p (hs hp)).le
  fac := d.fac
  col := d.col
  moving _ _ := rfl

theorem Listed.arithmetic (d : Listed s) (r : Range X F h j)
    (ha : AffineSample B P l k F X) (hs : s.S ⊆ P)
    (hb : ∀ b ∈ B, b.Prime ∧ Odd b) (u : Supported B l k F X)
    [NeZero (8 * ∏ b ∈ B, b)]
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h) :
    RowArithmetic (d.rows r ha hs) := by
  obtain ⟨fresh,neg⟩ := u.pool e g
  have hc := (affine_rows hb ha).1
  exact ⟨ha.slope,u.hk,u.hlb,u.hkb,fun p hp => ha.primes p (hs hp),
    fun p hp => ha.cutoffP p (hs hp),fun p hp => ha.cutoffN p (hs hp),
    fun p hp => few_factors (d.fac p hp),fun p hp => ha.odd p (hs hp),
    fun p hp => (u.co (hc.fixed p (hs hp)).symm).1,fun p hp => (u.co (hc.fixed p (hs hp)).symm).2,
    fresh,neg⟩

#print axioms Listed.arithmetic
end
end FourSelmer.NormGrid

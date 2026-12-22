import LCLink
import FixedNorm

/-! Splitting for the moving factors and for the full (possibly
nonsquarefree or negative) fixed-support factors. -/
open Finset FourSelmer.Place FourSelmer.NormGrid FourSelmer.Replace
noncomputable section
namespace FourSelmer.Family.Residue
variable {h n q : ℕ} {I Q B : Finset ℕ} {l k x : ℤ} {F X : ℝ}

lemma linked_moving (H : Pool8 h Q) (hi : I ⊆ Q) (e : Eligible I n) :
    Linked I n := by
  constructor
  · intro q hq _
    rw [Int.cast_natCast]
    have := H.eight _ (hi hq)
    exact square_of_one (by omega) (e.conditions.onSource _ hq)
  · intro r f hr hz
    rw [Int.cast_natCast] at hz
    have he := Nat.mem_primeFactors.mpr ⟨f.out,
      (CharP.cast_eq_zero_iff (ZMod r) r n).mp hz,e.free.ne_zero⟩
    exact square_of_one hr (e.conditions.onOther (H.basic.restrict hi) e.odd _ he)

lemma prod_squares [Fact q.Prime] {m : List ℕ}
    (s : ∀ r ∈ m, IsSquare (r:ℚ_[q])) : IsSquare (m.prod:ℚ_[q]) := by
  induction m with
  | nil => simp
  | cons a m ih =>
    rw [List.prod_cons,Nat.cast_mul]
    exact (s _ List.mem_cons_self).mul (ih fun _ hr => s _ (List.mem_cons_of_mem _ hr))

lemma linked_abs (H : Pool8 h Q) (hi : I ⊆ Q) (hn : n ≠ 0)
    (s : ∀ r : ℕ, r.Prime → r ∣ n → r ≠ 2 → ∀ q ∈ I, jacobiSym (r:ℤ) q = 1) :
    Linked I n := by
  constructor
  · intro q hq _
    rw [Int.cast_natCast,←Nat.prod_primeFactorsList hn]
    apply prod_squares
    intro r hr
    obtain ⟨hp,hd⟩ := (Nat.mem_primeFactorsList hn).mp hr
    by_cases e : r = 2
    · subst r
      simpa using split_two H (hi hq)
    have := H.eight _ (hi hq)
    exact square_of_one (by omega) (s r hp hd e q hq)
  · intro r f hr he
    rw [Int.cast_natCast] at he
    apply square_of_one hr
    have hd := (CharP.cast_eq_zero_iff _ r n).mp he
    apply product_symbol
    intro q hq
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (H.basic _ (hi hq)).2.1
      (f.out.odd_of_ne_two hr)]
    exact s r f.out hd hr q hq

lemma linked_old (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (u : Supported B l k F X) [NeZero (8 * ∏ b ∈ B, b)]
    (hm : 8 * ∏ b ∈ B, b ≤ h)
    (e : Q = window (classes (8 * ∏ b ∈ B, b) B) h)
    (hi : I ⊆ Q) (hx : x ≠ 0) (hd : x.natAbs ∣ l.natAbs*k.natAbs) :
    Linked I x := by
  let M := 8 * ∏ b ∈ B, b
  subst Q
  have H := Pool8.of_classes (M:=M) (dvd_mul_right _ _) B h
  have he : Linked I x.natAbs := by
    refine linked_abs H hi (Int.natAbs_ne_zero.mpr hx) ?_
    intro p hp hv h2 q hq
    have hn : ¬ p ∣ 8 := by
      rw [show 8 = (2:ℕ)^3 by decide]
      exact fun w => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow w))
    have hu := (hp.dvd_mul.mp (u.supp _ hp (hv.trans hd))).resolve_left hn
    have hp' : p ∈ B := by
      rw [← Nat.primeFactors_prod (s:=B) (fun b e => (hb b e).1)]
      exact Nat.mem_primeFactors.mpr ⟨hp,hu,(prod_pos fun b h => (hb b h).1.pos).ne'⟩
    exact ((actual_pool (M:=M) (dvd_mul_right _ _) (fun b h => ⟨(hb b h).2,
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun a => a) h) _⟩) hm q).mp (hi hq)).2.2.2.2 p hp'
  rw [Int.natCast_natAbs] at he
  rcases le_total 0 x with g|g
  · rwa [abs_of_nonneg g] at he
  rw [abs_of_nonpos g] at he
  simpa using he.neg H hi

#print axioms linked_moving
#print axioms linked_old
end FourSelmer.Family.Residue

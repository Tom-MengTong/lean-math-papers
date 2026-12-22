import PAMinor

/-! Fixed slopes, including the gap-two sample. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section

def fixed (a b c : ℕ) (X : ℝ) := sifted (c:ZMod 8) (2*X) a b

variable {a b c p : ℕ} {X : ℝ}

theorem affine_nat (a b p : ℕ) : affineValue a b p = a*p+b := by
  rw [affineValue,←Nat.cast_mul,←Nat.cast_add,Int.toNat_natCast]

theorem fixed_mem (hc : c = 3 ∨ c = 5) :
    p ∈ fixed a b c X ↔
    p.Prime ∧ X < p ∧ (p:ℝ) ≤ 2*X ∧ p%8=c ∧ Squarefree (a*p+b) := by
  rw [fixed,sifted,mem_filter,in_cell,ZMod.natCast_eq_natCast_iff,affine_nat,
    show 2*X/2=X by ring,show (p ≡ c [MOD 8]) ↔ p%8=c by
      change (p%8=c%8) ↔ _
      rw [Nat.mod_eq_of_lt (show c < 8 by omega)]]
  tauto

lemma odd_support (ha : Odd a) :
    ∀ q ∈ a.primeFactors, Nat.Prime q ∧ Odd q := by
  intro q h
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact ⟨hq,hq.odd_of_ne_two (fun e => ha.not_two_dvd_nat (e ▸ hd))⟩

lemma hit_mod {q : ℕ} (h : q ∈ a.primeFactors) : q ∣ modulus a.primeFactors :=
  dvd_mul_of_dvd_right (dvd_prod_of_mem (fun r => r) h) _

structure Shift (a b : ℕ) : Prop where
  pos : 0 < a
  odd : Odd a
  even : Even b
  power : ∃ w : ℕ, b = 2^w

lemma Shift.nonzero (S : Shift a b) : 0 < b := by
  obtain ⟨w,rfl⟩ := S.power
  positivity

lemma Shift.cop (S : Shift a b) (p : ℕ) : a.Coprime (a*p+b) := by
  rw [add_comm,Nat.coprime_add_mul_left_right]
  obtain ⟨w,t⟩ := S.power
  rw [t]
  exact (Nat.coprime_two_right.mpr S.odd).pow_right _

lemma Shift.base_cop (S : Shift a b) (hp : Odd p) :
    (modulus a.primeFactors).Coprime (a*p+b) := by
  refine Nat.Coprime.mul_left ((Nat.coprime_two_left.mpr
    ((S.odd.mul hp).add_even S.even)).pow_left 3) ?_
  exact Nat.Coprime.of_dvd_left (Nat.prod_primeFactors_dvd a) (S.cop p)

def control (B : Finset ℕ) (a : ℕ) : ℝ := 4 / density (modulus B) + 2*a + 4

lemma control_ge (B : Finset ℕ) (a : ℕ) :
    4 / density (modulus B) ≤ control B a ∧ 2*(a:ℝ)+4 ≤ control B a := by
  have h : 0 ≤ density (modulus B) := by unfold density; positivity
  have e : 0 ≤ 4/density (modulus B) := by positivity
  unfold control
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a]

lemma fixed_size (S : Shift a b) (hc : c = 3 ∨ c = 5) :
    ∀ᶠ X : ℝ in atTop, X ≤ control a.primeFactors a * log X * (fixed a b c X).card := by
  have hb := odd_support S.odd
  have : NeZero (modulus a.primeFactors) := ⟨(modulus_conditions hb).1.ne'⟩
  have F := many hb hc (show (0:ℝ) ≤ a+1 by positivity)
  have T : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [T.eventually F,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (b:ℝ)] with X e hx hx'
  refine rescale (density_pos _) hx (x:=2*X) (by linarith) le_rfl (control_ge _ _).1
    (e a b _ (by exact_mod_cast S.pos.ne') ?_ ?_)
  · intro q hq d
    rw [Int.natAbs_natCast] at d
    exact hit_mod (Nat.mem_primeFactors.mpr ⟨hq,d,S.pos.ne'⟩)
  intro p v
  have hp : (p:ℝ) ≤ 2*X := v.2.2.1
  have g : 0 < a*p+b := Nat.add_pos_right _ S.nonzero
  rw [affine_nat]
  refine ⟨by exact_mod_cast g,?_,S.base_cop (v.odd hc),?_⟩
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg a)]
  exact fun d => (fixed_mem hc).mpr ⟨v.1,by linarith [v.2.1],hp,v.2.2.2.1,d⟩

#print axioms fixed_size
end
end FourSelmer.PrimeSample

import PAFull

/-! The varying-center sample. The right-hand endpoint cannot be
an odd prime. Uniformity is in every center with fixed odd support. -/
open Finset Real Filter
namespace FourSelmer.PrimeSample
noncomputable section
open scoped Classical

def center (B : Finset ℕ) (c k : ℕ) : Finset ℕ :=
  (sifted (c:ZMod 8) (2*(k:ℝ)/3) (-1) k).filter
    fun p => ∀ q ∈ B, jacobiSym (-2*p:ℤ) q = -1

structure Center (B : Finset ℕ) (k : ℕ) : Prop where
  dvd : modulus B ∣ k
  primes : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ k → q ∈ B

variable {B : Finset ℕ} {c k p : ℕ}

lemma center_value (k p : ℕ) : affineValue (-1) k p = k-p := by
  rw [affineValue,neg_one_mul]
  omega

lemma center_mem (hc : c = 3 ∨ c = 5) :
    p ∈ center B c k ↔ p.Prime ∧ (k:ℝ)/3 < p ∧ (p:ℝ) < 2*k/3 ∧
      p%8=c ∧ Squarefree (k-p) ∧ ∀ q ∈ B, jacobiSym (-2*p:ℤ) q = -1 := by
  rw [center,mem_filter,sifted,mem_filter,in_cell,ZMod.natCast_eq_natCast_iff,
    center_value,show (2*(k:ℝ)/3)/2=k/3 by ring,show (p ≡ c [MOD 8]) ↔ p%8=c by
      change (p%8=c%8) ↔ _
      rw [Nat.mod_eq_of_lt (show c < 8 by omega)]]
  constructor
  · rintro ⟨⟨⟨hp,u,v,w⟩,d⟩,e⟩
    refine ⟨hp,u,lt_of_le_of_ne v ?_,w,d,e⟩
    intro he
    have t : 3*p = 2*k := by exact_mod_cast (show 3*(p:ℝ) = 2*k by linarith)
    omega
  rintro ⟨hp,u,v,w,d,e⟩
  exact ⟨⟨⟨hp,u,v.le,w⟩,d⟩,e⟩

lemma Center.cop (K : Center B k) (hp : p ≤ k)
    (hu : IsUnit (p : ZMod (modulus B))) : (modulus B).Coprime (k-p) := by
  apply Nat.Coprime.symm
  apply (ZMod.isUnit_iff_coprime (k-p) (modulus B)).mp
  rw [Nat.cast_sub hp,(ZMod.natCast_eq_zero_iff _ _).mpr K.dvd,zero_sub]
  exact hu.neg

lemma Center.dvd8 (K : Center B k) : 8 ∣ k := dvd_trans (dvd_mul_right _ _) K.dvd

lemma center_size (hb : ∀ q ∈ B, Nat.Prime q ∧ Odd q) (hc : c = 3 ∨ c = 5) :
    ∀ᶠ k : ℕ in atTop, Center B k →
      (k:ℝ) ≤ control B 1 * log k * (center B c k).card := by
  have : NeZero (modulus B) := ⟨(modulus_conditions hb).1.ne'⟩
  have F := many hb hc (show (0:ℝ) ≤ 2 by norm_num)
  have T : Tendsto (fun k : ℕ => 2*(k:ℝ)/3) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)).atTop_div_const (by norm_num)
  filter_upwards [T.eventually F,eventually_ge_atTop (2:ℕ)] with k e hk
  intro K
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine rescale (density_pos _) hk' (x:=2*(k:ℝ)/3) (by linarith) (by linarith)
    (control_ge B 1).1 (e (-1) k _ (by norm_num) ?_ ?_)
  · intro q hq d
    norm_num at d
    exact (hq.ne_one d).elim
  intro p v
  have hp : p < k := Nat.cast_lt (α:=ℝ) |>.mp (by linarith [v.2.2.1])
  rw [center_value,neg_one_mul,Nat.cast_sub hp.le]
  refine ⟨by omega, by linarith [Nat.cast_nonneg (α:=ℝ) p], K.cop hp.le
    (v.2.2.2.unit hc hb),?_⟩
  intro sf
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨v.mem8,by rwa [center_value]⟩,v.2.2.2.2⟩

#print axioms center_mem
#print axioms center_size
end
end FourSelmer.PrimeSample

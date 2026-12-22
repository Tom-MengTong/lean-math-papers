import ShortBranch
import ShortCorrection
import LabelScale

/-! Select a short solution for every column character. The true
branch bits and the prescribed bits have symmetric difference
supported on the content, giving a bounded correction. -/
open Finset FourSelmer.Replace FourSelmer.Short
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {A U t p h : ℕ} {a : Local A U} (d : Local A U) (f : Factors U t)

lemma Factors.primeAt (i : Fin t) : f.s i ∈ U.primeFactors := by
  rw [← f.full]
  exact mem_image_of_mem _ (mem_univ _)

def Factors.signed (e : Bits (Fin t)) : Local A U :=
  { d with
    r := fun p => if p ∈ f.part e then -d.r p else d.r p
    hr := by
      intro p hp
      split
      · rw [neg_sq,d.hr _ hp]
      · exact d.hr _ hp }

lemma Factors.negative (e : Bits (Fin t)) (i : Fin t) :
    f.s i ∈ f.part e ↔ e i = 1 := by
  constructor
  · intro hp
    obtain ⟨j,hj,h⟩ := mem_image.mp hp
    rw [← f.s.injective h]
    exact (mem_filter.mp hj).2
  · intro hi
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

def actualBit (P : Reduced a) (i : Fin t) : Bit :=
  if (P.x:ZMod (f.s i))+d.r (f.s i)*P.y = 0 then 1 else 0

theorem branch_bits (e : Bits (Fin t)) (P : Primitive (f.signed d e))
    (i : Fin t) (hi : ¬f.s i ∣ P.g) : e i = actualBit d f P.toReduced i := by
  have hp := f.primeAt i
  have he := P.branch (f.s i) hp hi
  change (P.x:ZMod (f.s i)) =
    (if f.s i ∈ f.part e then -d.r (f.s i) else d.r (f.s i))*P.y at he
  simp only [f.negative] at he
  unfold actualBit
  rcases bit_zero_or_one (e i) with h|h
  · rw [ite_eq_right (by rw [h]; exact zero_ne_one)] at he
    have hneg := mt (P.toReduced.branches hp (d.hr _ hp)).mp (not_not.mpr he)
    rw [ite_eq_right hneg,h]
  · rw [ite_eq_left h,neg_mul] at he
    rw [ite_eq_left (eq_neg_iff_add_eq_zero.mp he),h]

theorem bounded_correction (e : Bits (Fin t)) (P : Primitive (f.signed d e)) :
    let D := f.fac (e+actualBit d f P.toReduced)
    D ∣ U ∧ D ∣ P.g ∧ 0 < D ∧ D^2 < 2*A :=
  ⟨f.dvd _,correction_dvd P.gp.ne' (branch_bits d f e P),
    correction_size P.gp (branch_bits d f e P) P.gb⟩

theorem small_correction (e : Bits (Fin t)) (P : Primitive (f.signed d e))
    (hh : 1 ≤ h) (hA : (A:ℝ) ≤ cap h 160) :
    f.fac (e+actualBit d f P.toReduced) ∈ Ioc 0 (ceiling h) := by
  obtain ⟨_,_,h1,h2⟩ := bounded_correction d f e P
  exact small_factor hh h1 h2 hA

theorem no_correction (e : Bits (Fin t)) (P : Primitive (f.signed d e))
    (hu : U.Prime) (hb : 2*A ≤ U^2) :
    f.fac (e+actualBit d f P.toReduced) = 1 :=
  correction_zero hu P.gp ((Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp
    (P.gb.trans_le hb)) (branch_bits d f e P)

#print axioms bounded_correction
#print axioms small_correction
#print axioms no_correction
end
end FourSelmer.NormGrid

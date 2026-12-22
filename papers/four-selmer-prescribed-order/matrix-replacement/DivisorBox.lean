import ShortCorrection
import SelectedBox

/-! Compute the congruence for the extra factor U of the affine
coordinate on the W-only branch, removing its common primes with z. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {m z q p u : ℕ} {l k : ℤ}

def clean (u z : ℕ) := u / u.gcd z

lemma clean_dvd (u z : ℕ) : clean u z ∣ u :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
lemma clean_pos (h : 0 < u) (z : ℕ) : 0 < clean u z := Nat.pos_of_dvd_of_pos (clean_dvd u z) h
lemma clean_small (u z : ℕ) : clean u z ≤ u := Nat.div_le_self _ _
lemma clean_unit (hu : Squarefree u) (z : ℕ) : IsUnit (z:ZMod (clean u z)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_div_gcd_of_squarefree hu).symm
lemma clean_loss (hz : 0 < z) (u : ℕ) : u ≤ clean u z * z :=
  calc
    _ = clean u z * u.gcd z := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hz (Nat.gcd_dvd_right _ _))

def conicRes (l k : ℤ) (m z : ℕ) (hu : IsUnit (l:ZMod m)) : ℤ :=
  ((- (k:ZMod m)*z^2 * (↑hu.unit⁻¹ : ZMod m)).val : ℤ)

theorem conic_unit [NeZero m] (hl : IsUnit (l:ZMod m)) (hk : IsUnit (k:ZMod m))
    (hz : IsUnit (z:ZMod m)) : IsUnit (conicRes l k m z hl : ZMod m) := by
  rw [conicRes,Int.cast_natCast,ZMod.natCast_zmod_val]
  exact (hk.neg.mul (hz.pow 2)).mul (Units.isUnit _)

lemma w_residue [NeZero m] (hl : IsUnit (l:ZMod m)) (hz : 0 < z)
    (hd : (m:ℤ) ∣ l*p+k) :
    ((Decoder.W z hz).line p : ZMod m) = (conicRes l k m z hl : ZMod m) := by
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hd
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast] at e
  have he : (l:ZMod m)*p = -k := eq_neg_of_add_eq_zero_left e
  have hh : (l:ZMod m)*(↑hl.unit⁻¹ : ZMod m) = 1 := hl.unit.mul_inv
  rw [conicRes,Int.cast_natCast,ZMod.natCast_zmod_val,←he,Decoder.line,Decoder.W]
  simp only [one_mul,add_zero,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  calc
    _ = (p:ZMod m)*z^2 * ((l:ZMod m)*(↑hl.unit⁻¹ : ZMod m)) := by rw [hh,mul_one]
    _ = _ := by ring

theorem w_clean {N : ℕ} (hn : (N : ℤ) = l*p+k)
    (hu : u ∣ N) (hs : Squarefree N) (hz : 0 < z)
    (hl : IsUnit (l:ZMod (clean u z))) (hk : IsUnit (k:ZMod (clean u z))) :
    IsUnit (conicRes l k (clean u z) z hl : ZMod (clean u z)) ∧
    ((Decoder.W z hz).line p : ZMod (clean u z)) =
        (conicRes l k (clean u z) z hl : ZMod (clean u z)) := by
  have hsu := hs.squarefree_of_dvd hu
  let _ : NeZero (clean u z) := ⟨(clean_pos (Nat.pos_of_ne_zero hsu.ne_zero) _).ne'⟩
  exact ⟨conic_unit hl hk (clean_unit hsu z),w_residue hl hz
    (hn ▸ (Int.natCast_dvd_natCast.mpr ((clean_dvd u z).trans hu)))⟩

#print axioms w_clean
#print axioms clean_loss
end
end FourSelmer.NormGrid

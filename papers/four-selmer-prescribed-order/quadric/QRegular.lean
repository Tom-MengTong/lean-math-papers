import QIndex
/-! The arithmetic progression sum at coprime and fully fixed moduli.
Carry the class by an integer representative throughout CRT. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R : ℕ} [NeZero l] {G : Rect}

def fits (G : Rect) (R : ℕ) (x : Pt) := (R:ℤ) ∣ G.value x - G.b
omit [NeZero l] in
lemma fits_of_good [NeZero R] {s : Vec4 R} (h : G.good s) : fits G R (Residue.lift s) := by
  rw [fits,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  unfold Rect.good at h
  simpa only [Residue.lift,Rect.value,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
    Int.cast_natCast,ZMod.natCast_zmod_val] using h

omit [NeZero l] in
lemma fits.restrict {x : Pt} (h : fits G R x) (hd : l ∣ R) : fits G l x :=
  dvd_trans (Int.natCast_dvd_natCast.mpr hd) h

lemma progress_coprime (hc : R.Coprime l) (h : ℤ) (a : (ZMod l)ˣ) (x y : ℤ) :
    progress R h a x = progress R h a y := by
  let u := (ZMod.isUnit_iff_coprime R l).mpr hc
  have he (s : ℤ) : progress R h a s = ∑ z : ZMod l, coord h a z := by
    let e : ZMod l ≃ ZMod l :=
      ⟨fun z => (s:ZMod l) + (u.unit:ZMod l)*z,
       fun w => (↑u.unit⁻¹:ZMod l)*(w-(s:ZMod l)),
       fun z => by dsimp only; rw [add_sub_cancel_left,←mul_assoc,Units.inv_mul,one_mul],
       fun w => by dsimp only; rw [←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]⟩
    exact e.sum_comp (coord h a)
  rw [he,he]

lemma progress_fixed (hd : l ∣ R) (h : ℤ) (a : (ZMod l)ˣ) (s : ℤ) :
    progress R h a s = l * coord h a s := by
  rw [progress]
  simp only [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_mul,add_zero,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]

lemma char_inj (x : ZMod l) : ZMod.stdAddChar x = 1 → x = 0 := by
  intro he
  have ht : E (x.val / (l:ℝ)) = 1 := by
    have hx := E_mod (m:=l) (x.val:ℤ)
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val,he] using hx
  obtain ⟨k,hk⟩ := Farey.E_one.mp ht
  have hl : (0:ℝ) < l := by exact_mod_cast NeZero.pos _
  rw [div_eq_iff hl.ne',mul_comm] at hk
  have he' : (l:ℤ) ∣ (x.val:ℤ) := ⟨k,by exact_mod_cast hk⟩
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he'
  simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using hh

#print axioms progress_coprime
end
end FourSelmer.Arc.Expand

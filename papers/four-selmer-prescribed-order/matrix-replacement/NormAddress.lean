import QuadWords
/-! From the selected integer point alone, recover the row and, away
from the fixed bad primes, its address modulo the moving prime. -/
open Finset FourSelmer.Replace
namespace FourSelmer.NormGrid
noncomputable section
variable {p q : ℕ} {A k l : ℤ}

def symbol (q : ℕ) (a : ℤ) : ℂ := (jacobiSym a q : ℂ)
def chi (q : ℕ) (a : ZMod q) := symbol q a.val
lemma ch_eq [Fact q.Prime] (u : ZMod q) :
    chi q u = (quadraticChar (ZMod q) u : ℂ) := by
  simp only [chi,symbol,←jacobiSym.legendreSym.to_jacobiSym q,legendreSym,Int.cast_natCast,
    ZMod.natCast_zmod_val]

lemma ch_split [Fact q.Prime] (δ : ZMod q) (x : Plane q) :
    chi q (x.1 + δ*x.2) = splitChar δ x := ch_eq _

lemma symbol_bound (q : ℕ) (a : ℤ) : ‖symbol q a‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a q with h|h|h <;> simp [symbol,h]

lemma symbol_mul (q : ℕ) (a b : ℤ) :
    symbol q (a*b) = symbol q a * symbol q b := by
  simp [symbol,jacobiSym.mul_left]

lemma symbol_res [Fact q.Prime] (a : ℤ) : chi q a = symbol q a := by
  rw [ch_eq,symbol,←jacobiSym.legendreSym.to_jacobiSym q]; rfl

lemma unit_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
  (norm_mul a b).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hb)

structure Decoder where
  l : ℤ
  k : ℤ
  z : ℕ
  slope : l ≠ 0
  pos : 0 < z

namespace Decoder
variable (d : Decoder)
def W (z : ℕ) (hz : 0 < z) : Decoder := ⟨1,0,z,one_ne_zero,hz⟩
def line (p : ℕ) : ℤ := (d.l*p+d.k)*d.z^2
def recover (n : ℤ) := ((n / d.z^2 - d.k) / d.l).toNat
def read (q : ℕ) (u : ZMod q) := ((u - d.k*(d.z:ZMod q)^2) *
    ((d.l:ZMod q)*(d.z:ZMod q)^2)⁻¹).val
def clear (q : ℕ) := (d.l : ZMod q) ≠ 0 ∧ ¬ q ∣ d.z
instance (q : ℕ) : Decidable (d.clear q) := by unfold clear; infer_instance

lemma recover_line (p : ℕ) : d.recover (d.line p) = p := by
  have hz : (d.z : ℤ) ≠ 0 := by exact_mod_cast d.pos.ne'
  simp [recover,line,Int.mul_ediv_cancel _ (pow_ne_zero 2 hz),
    Int.mul_ediv_cancel_left _ d.slope]

theorem injective : Function.Injective d.line :=
  Function.LeftInverse.injective (show Function.LeftInverse d.recover d.line from d.recover_line)

lemma read_line [Fact q.Prime] (hc : d.clear q) (p : ℕ) :
    d.read q (d.line p) = p%q := by
  have hz : (d.z : ZMod q) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (ZMod q) q]
    exact hc.2
  have h : (d.l:ZMod q)*d.z^2 ≠ 0 := mul_ne_zero hc.1 (pow_ne_zero 2 hz)
  have he : (d.line p:ZMod q) - d.k*(d.z:ZMod q)^2 = p * ((d.l:ZMod q)*d.z^2) := by
    unfold line
    push_cast
    ring
  rw [read,he,mul_inv_cancel_right₀ h,ZMod.val_natCast]

def address (q : ℕ) (n : ℤ) :=
  if d.clear q then d.read q (n:ZMod q) else d.recover n % q

theorem address_line [Fact q.Prime] (p : ℕ) : d.address q (d.line p) = p%q := by
  unfold address
  split
  · next h => exact d.read_line h p
  · rw [d.recover_line]

lemma address_norm (hc : d.clear q) (x : ℤ × ℤ) (A : ℤ) :
    d.address q (normZ A x) = d.read q (N A (plane q x)) := by
  rw [address,ite_eq_left hc,N_plane]
end Decoder

#print axioms Decoder.address_line
#print axioms Decoder.injective
#print axioms ch_split
end
end FourSelmer.NormGrid

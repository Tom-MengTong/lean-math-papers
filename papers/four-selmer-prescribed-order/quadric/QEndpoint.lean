import QNeighbor
/-! Both endpoints represent the same point of the circle, including
the pair that crosses zero. The determinant computation is modulo ld. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P : ℕ}
def width (l : Den P) (a : (ZMod l.val)ˣ) : ℕ :=
  l.val * (l.val + (step l a).val)
lemma width_pos (l : Den P) (a : (ZMod l.val)ˣ) : 0 < width l a :=
  Nat.mul_pos (den_pos l) (Nat.add_pos_left (den_pos l) _)

def middle (x : Center P) := posZ (x.2 : ZMod x.1.val)
def finish (x : Center P) := middle x + 1 / (width x.1 x.2 : ℝ)
def start (x : Center P) := middle x - 1 / (width x.1 (-x.2) : ℝ)

lemma adj_mod (l d : Den P) (a : (ZMod l.val)ˣ) (b : (ZMod d.val)ˣ)
    (hc : l.val.Coprime d.val) (ha : (d.val:ZMod l.val) = - ↑a⁻¹)
    (hb : (l.val:ZMod d.val) = ↑b⁻¹) :
    ∃ k : ℤ, (↑a : ZMod l.val).val * (d.val:ℤ) + 1 - (↑b : ZMod d.val).val*l.val =
      (l.val:ℤ)*d.val*k := by
  apply IsCoprime.mul_dvd
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using hc)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,ha,ZMod.natCast_self,mul_zero,sub_zero,mul_neg,
      Units.mul_inv,neg_add_cancel]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_self,mul_zero,zero_add,ZMod.natCast_zmod_val,hb,Units.mul_inv,sub_self]

lemma adj_endpoint (l d : Den P) (a : (ZMod l.val)ˣ) (b : (ZMod d.val)ˣ)
    (hd : step l a = d) (hl : step d (-b) = l) (hb : (l.val:ZMod d.val) = ↑b⁻¹) :
    ∃ k : ℤ, finish ⟨l,a⟩ = start ⟨d,b⟩ + k := by
  have hc : l.val.Coprime d.val := hd ▸ (step_coprime l a).symm
  obtain ⟨k,hk⟩ := adj_mod l d a b hc (hd ▸ step_res l a) hb
  have hk' : ((↑a : ZMod l.val).val:ℝ)*d.val + 1 - (↑b : ZMod d.val).val*(l.val:ℝ)
      = (l.val:ℝ)*d.val*k := by exact_mod_cast hk
  have h1 : (0:ℝ) < l.val := by exact_mod_cast den_pos l
  have h2 : (0:ℝ) < d.val := by exact_mod_cast den_pos d
  refine ⟨k,?_⟩
  simp only [finish,start,middle,posZ,width,hd,hl,Nat.cast_mul,Nat.cast_add]
  rw [add_comm (d.val:ℝ) l.val]
  field_simp
  linear_combination (l.val + (d.val:ℝ)) * hk'

lemma endpoints (x : Center P) (n : ℤ) :
    E (n * finish x) = E (n * start (neighbor P x)) := by
  rcases x with ⟨l,a⟩
  have hd : - -(back l a) = back l a := Units.ext (by rw [Units.val_neg,Units.val_neg,neg_neg])
  have hb : (l.val:ZMod (step l a).val) = ↑(-(back l a))⁻¹ := by
    simp [back_inv]
  obtain ⟨k,hk⟩ := adj_endpoint l (step l a) a (-back l a) rfl (by rw [hd,step_back]) hb
  rw [hk,mul_add,E_add,←Int.cast_mul,E_int,mul_one]
  rfl

#print axioms endpoints
end
end FourSelmer.Arc.Farey

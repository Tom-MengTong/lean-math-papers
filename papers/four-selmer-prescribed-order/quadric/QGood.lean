import QCrude
/-! Over a good prime the two quadratic characters cancel in each
pair of coordinates. No loss at zero linear frequency is necessary. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma point_scale (hp : p ≠ 2) (h₂ : (2:ZMod p) ≠ 0)
    {h : ℤ} {r : ZMod p} (hr : r ≠ 0) (hh : (h:ZMod p) ≠ 0) (c : ℤ) :
    ∃ u : ZMod p, ∃ B : ℂ, ‖B‖ ≤ √p ∧ ∀ a : (ZMod p)ˣ,
      atom r a h c = ZMod.stdAddChar (u * (↑a⁻¹ : ZMod p)) *
        ((quadraticChar (ZMod p) (a:ZMod p):ℂ) * B) := by
  let d := r * (h:ZMod p)
  let v := r * (c:ZMod p)
  have hd : d ≠ 0 := mul_ne_zero hr hh
  refine ⟨-(v^2 / (4*d)),Conic.G d,Conic.gauss_norm h₂ hd,fun a => ?_⟩
  have ha : (a:ZMod p) ≠ 0 := a.ne_zero
  have hq : atom r a h c = Conic.twist ((a:ZMod p)*d) v := by
    unfold atom Conic.twist
    refine sum_congr rfl fun x _ => ?_
    congr 1
    unfold d v
    ring
  rw [hq,Conic.complete_square h₂ (mul_ne_zero ha hd),Conic.gauss_scale hp ha hd,
    ←ZMod.inv_coe_unit]
  have hf : (4:ZMod p) ≠ 0 := by rw [show (4:ZMod p)=2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  have hz : -(v^2 / (4*((a:ZMod p)*d))) = -(v^2 / (4*d)) * (a:ZMod p)⁻¹ := by
    field_simp
  rw [hz]

lemma good_pair (hp : p ≠ 2) (h₂ : (2:ZMod p) ≠ 0)
    {h : ℤ × ℤ} {r : ZMod p} (hr : r ≠ 0) (hh : (h.1:ZMod p) ≠ 0)
    (hh' : (h.2:ZMod p) ≠ 0) (c : ℤ × ℤ) :
    ∃ u : ZMod p, ∃ B : ℂ, ‖B‖ ≤ p ∧ ∀ a : (ZMod p)ˣ,
      pair r a h c = ZMod.stdAddChar (u*(↑a⁻¹ : ZMod p)) * B := by
  obtain ⟨u,A,hA,ha⟩ := point_scale hp h₂ hr hh c.1
  obtain ⟨v,B,hB,hb⟩ := point_scale hp h₂ hr hh' c.2
  refine ⟨u+v,A*B,?_,fun a => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hA hB (norm_nonneg _) (sqrt_nonneg _)).trans
      (Real.mul_self_sqrt (by positivity)).le
  have hs : (quadraticChar (ZMod p) (a:ZMod p):ℂ)^2 = 1 := by
    exact_mod_cast quadraticChar_sq_one a.ne_zero
  rw [pair,ha,hb,add_mul,AddChar.map_add_eq_mul]
  linear_combination
    (ZMod.stdAddChar (u * (↑a⁻¹:ZMod p)) * ZMod.stdAddChar (v * (↑a⁻¹:ZMod p)) * A*B) * hs

#print axioms good_pair
end
end FourSelmer.Arc.Residue

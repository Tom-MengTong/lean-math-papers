import QCrude
/-! Split the complete sum, including its inverse-frequency weight.
Both CRT multipliers are retained as units. -/
open Finset RML.ExpSum.Weil FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]

lemma atom_crt (hc : m.Coprime n) (r : ZMod (m*n)) (a : (ZMod (m*n))ˣ) (h c : ℤ) :
    atom r a h c = atom (Conic.left hc r) (crtUnitsEquiv hc a).1 h c *
      atom (Conic.right hc r) (crtUnitsEquiv hc a).2 h c := by
  let f {k : ℕ} [NeZero k] (s : ZMod k) (v : (ZMod k)ˣ) (x : ZMod k) :=
    ZMod.stdAddChar (s * ((v:ZMod k)*(h:ZMod k)*x^2+(c:ZMod k)*x))
  let e := crtUnitsEquiv hc
  let d := ZMod.chineseRemainder hc
  trans ∑ y : ZMod m × ZMod n,
    f (Conic.left hc r) (e a).1 y.1 * f (Conic.right hc r) (e a).2 y.2
  · apply Fintype.sum_equiv d.toEquiv
    intro x
    rw [←stdAddChar_mul_eq_crt_zmod hc]
    have h₁ : ((e a).1:ZMod m) = (d (a:ZMod (m*n))).1 := rfl
    have h₂ : ((e a).2:ZMod n) = (d (a:ZMod (m*n))).2 := rfl
    simp only [f,h₁,h₂,Conic.left,Conic.right,d,RingEquiv.toEquiv_eq_coe,
      RingEquiv.coe_toEquiv,map_mul,map_add,map_intCast,
      Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,pow_two,
      Prod.fst_intCast,Prod.snd_intCast,←mul_assoc]
  rw [Fintype.sum_prod_type]
  rw [atom,atom,sum_mul_sum]

lemma entry_crt (hc : m.Coprime n) (r : ZMod (m*n)) (a : (ZMod (m*n))ˣ)
    (G : Rect) (c : Pt) (u : ℤ) :
    entry r a G c u =
      entry (Conic.left hc r) (crtUnitsEquiv hc a).1 G c u *
      entry (Conic.right hc r) (crtUnitsEquiv hc a).2 G c u := by
  let e := crtUnitsEquiv hc
  let d := ZMod.chineseRemainder hc
  have h₁ (v : (ZMod (m*n))ˣ) : ((e v).1:ZMod m) = (d (v:ZMod (m*n))).1 := rfl
  have h₂ (v : (ZMod (m*n))ˣ) : ((e v).2:ZMod n) = (d (v:ZMod (m*n))).2 := rfl
  have hb₁ : (↑(e a).1⁻¹:ZMod m) = (d (↑a⁻¹:ZMod (m*n))).1 := by
    rw [←h₁,map_inv,Prod.fst_inv]
  have hb₂ : (↑(e a).2⁻¹:ZMod n) = (d (↑a⁻¹:ZMod (m*n))).2 := by
    rw [←h₂,map_inv,Prod.snd_inv]
  unfold entry fourGauss pair
  rw [←stdAddChar_mul_eq_crt_zmod hc]
  simp only [atom_crt hc]
  simp only [e] at h₁ h₂ hb₁ hb₂
  simp only [h₁,h₂,hb₁,hb₂,Conic.left,Conic.right,d,map_mul,map_add,map_neg,map_intCast,
    Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,Prod.fst_neg,Prod.snd_neg,
    Prod.fst_intCast,Prod.snd_intCast,←mul_assoc]
  ring

theorem bulk_crt (hc : m.Coprime n) (r : ZMod (m*n)) (G : Rect) (c : Pt) (u : ℤ) :
    bulk r G c u = bulk (Conic.left hc r) G c u * bulk (Conic.right hc r) G c u := by
  unfold bulk
  rw [sum_mul_sum,←Fintype.sum_prod_type' (fun a b => entry (Conic.left hc r) a G c u *
      entry (Conic.right hc r) b G c u)]
  exact Fintype.sum_equiv (crtUnitsEquiv hc).toEquiv _ _ (fun a => entry_crt hc r a G c u)

#print axioms bulk_crt
end
end FourSelmer.Arc.Residue

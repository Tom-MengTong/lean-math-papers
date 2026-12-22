import NatSign

/-! Lift the specified residue root, not just one of the two signs.
Every choice is made before selecting a target. -/
open FourSelmer.Short FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {p A : ℕ} [Fact p.Prime] {δ : ZMod p}

lemma lift_of_sq {u : ℚ_[p]} (hu : u^2 = A) :
    ∃ r : ℤ_[p], (r:ℚ_[p]) = u ∧ r^2 = A := by
  have h : ‖u‖^2 ≤ 1 := by
    rw [← norm_pow,hu,← PadicInt.coe_natCast,PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  let r : ℤ_[p] := ⟨u,by change ‖u‖ ≤ 1; nlinarith [sq_nonneg (‖u‖-1)]⟩
  exact ⟨r,rfl,PadicInt.coe_inj.mp hu⟩

lemma lift_root (hp : p ≠ 2) (ha : (A:ZMod p) ≠ 0) (hr : δ^2 = A) :
    ∃ r : ℤ_[p], r^2 = A ∧ PadicInt.toZMod r = δ := by
  have hn : ¬ (p : ℤ) ∣ (A:ℤ) := by
    exact_mod_cast mt (CharP.cast_eq_zero_iff (ZMod p) p A).mpr ha
  have hs : IsSquare (A:ℚ_[p]) := by
    rw [← Int.cast_natCast,TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one hp hn]
    rw [legendreSym,Int.cast_natCast,← hr]
    exact quadraticChar_sq_one' (fun e => ha (by rw [←hr,e]; simp))
  obtain ⟨x,hx⟩ := hs
  obtain ⟨r,_,he⟩ := lift_of_sq (A:=A) (show x^2 = A by rw [sq,←hx])
  have hsq : PadicInt.toZMod r ^2 = δ^2 := by rw [← map_pow,he,map_natCast,hr]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
  · exact ⟨r,he,h⟩
  · exact ⟨-r,by rw [neg_sq,he],by rw [map_neg,h,neg_neg]⟩

def SplitAt (A p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ (A:ZMod p) ≠ 0 ∧ IsSquare (A:ZMod p)

lemma split_of_root (hp : p ≠ 2) (ha : (A:ZMod p) ≠ 0) (hr : δ^2 = A) :
    SplitAt A p := ⟨Fact.out,hp,ha,δ,by rw [←sq,hr]⟩

theorem root_lifts (b : ∀ p : ℕ, ZMod p)
    (hb : ∀ p, SplitAt A p → b p ^ 2 = A) :
    ∀ p (h : SplitAt A p), letI : Fact p.Prime := ⟨h.1⟩
      ∃ r : ℤ_[p], r^2 = A ∧ PadicInt.toZMod r = b p := by
  intro p h
  let : Fact p.Prime := ⟨h.1⟩
  exact lift_root h.2.1 h.2.2.1 (hb p h)

#print axioms root_lifts
end
end FourSelmer.Place

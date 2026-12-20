module

public import CasselsArithmetic.FlexibleInjection

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Flexible
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

open QuotientAddGroup
open GlobalTag Atlas
variable {τ : Places}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2

include c a v s
theorem secondary (k : J → F) (nz : k ≠ 0)
    (u : passes D q k (dot (eps ∘ q) k) 1) (τ : Places) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ y : (Xcurve r D).selmerGroup (L := Loc) τ 2, mk' (line h τ) y ≠ 0 ∧ Secondary y.val (scalar q (dot (eps ∘ q) k) 0 k) := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨φ,d,_⟩ := h.quotient
  change Isogeny (Y).toAffine (Xcurve r D).toAffine at φ
  have d' := φ.degree_dual.trans d
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans d') (natCard_kummerCoeff (two_unit ℚ))
  have f := (local_iff h c a v s k _).2.mpr ⟨rfl,u⟩
  obtain ⟨b,m,y,t,_⟩ := (inSelmer_iff (V := Xcurve r D)
    φ.dual d' h.only_two.1 i τ _).mpr f
  refine ⟨toOrdinary τ d' (φ.dual.selmerGroupToTorsion (L := Loc) τ y),
    fun e => nz ?_,?_⟩
  · have u' := t.symm
    rcases killed h φ.dual d' y e with z|z
    · rw [z,AddSubgroup.coe_zero,map_zero] at u'
      exact support_zero s.sp _ _ m (v := 1) (Or.inl rfl) (by simpa [value] using u')
    obtain ⟨w,j,_,l⟩ := isogeny_five (V := Xcurve r D)
      φ.dual d' h.only_two.1 i (k := (r.W:ℚ)^2*D) (by unfold coeffB;ring)
    rw [z] at u'
    exact support_zero s.sp _ _ m (Or.inr j) (u'.trans l)
  erw [toOrdinary_apply (b := r) d']
  exact signed h φ d i y m t

end Flexible
end
end CasselsRelations.Arith

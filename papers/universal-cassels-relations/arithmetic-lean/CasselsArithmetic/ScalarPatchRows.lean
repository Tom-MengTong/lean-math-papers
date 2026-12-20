module

public import CasselsArithmetic.ScalarPatchProducts
public import CasselsArithmetic.ScalarPatchReciprocity
public import CasselsArithmetic.TargetSlotsThin

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {q : J → ℕ}
  [(Xcurve r D).IsElliptic] [(model (coeffA r D) (coeffB r D)).IsElliptic]
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D q) (v : covered o r)
  (φ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (e : φ.degree = 2)
variable (P : Finset Nat.Primes)

omit [Fintype J] in
include h c s v e in
theorem confined_products (keep : ∀ p : Nat.Primes, retained q p.val → p ∈ P)
    {η : (ofIsogeny φ.dual).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}
    (j : Function.Bijective η) {U : Finset Nat.Primes} (sub : U ⊆ P)
    {x : rawKernel φ.dual} (b : IntRow φ.dual η (num U) x) :
    confined φ P (diag φ τ x) := by
  have d' := φ.degree_dual.trans e
  constructor
  · apply (diag_zero φ τ .real _).mpr
    apply (eq_zero_iff _).mpr
    obtain ⟨z,hz,k⟩ := b
    apply (local_selmer φ.dual d' h.only_two.2 j k (K := Loc .real) (τ .real)).mpr
    rw [hz,map_intCast,Int.cast_natCast]
    have m : 0 < (num U : ℝ) := by exact_mod_cast positive U
    exact hit_square (K := Loc .real) m.ne' (real_square m.le)
  · intro p off
    let _ : Fact p.val.Prime := ⟨p.property⟩
    apply (diag_zero φ τ (fp p) _).mpr
    apply (intRow_zero φ.dual d' h.only_two.2 j τ b p.val).mpr
    rw [Int.cast_natCast]
    have t : ‖(num U : ℚ_[p.val])‖ = 1 := away p (fun u => off (sub u))
    exact TargetSlots.outside h c s v (fun g => off (keep _ g))
      (norm_pos_iff.mp (by rw [t];norm_num)) ⟨1,by simp [t]⟩

omit [Fintype J] in
include h c s v e in
theorem products (keep : ∀ p : Nat.Primes, retained q p.val → p ∈ P) :
    ∃ g : ↥P.powerset → rawKernel φ.dual, Function.Injective g ∧
      ∀ t, confined φ P (diag φ τ (g t)) := by
  obtain ⟨η,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans (φ.degree_dual.trans e))
    (natCard_kummerCoeff (two_unit ℚ))
  choose g z using fun U => intRow_exists φ.dual j
    (show (num U : ℤ) ≠ 0 by exact_mod_cast (positive U).ne')
  refine ⟨fun u => g u.val,(distinct φ.dual g z).comp Subtype.val_injective,?_⟩
  intro u
  exact confined_products τ h c s v φ e P keep j (Finset.mem_powerset.mp u.property) (z u.val)

end ScalarPatch
end
end CasselsRelations.Arith

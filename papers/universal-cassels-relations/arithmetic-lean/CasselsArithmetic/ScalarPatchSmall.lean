module

public import CasselsArithmetic.TargetSlotsThin
public import CasselsArithmetic.ScalarPatchSlots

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
include h c s v e τ in
theorem small (p : Nat.Primes) : ThinSlot (Slot φ (fp p)) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let K := Loc (fp p)
  have ge : (φ.baseChange K).dual = φ.dual.baseChange K :=
    (Isogeny.dual_map φ (algebraMap ℚ K)).symm
  change ThinSlot (rawKernel (φ.baseChange K).dual ⧸ (φ.baseChange K).dual.kummerMap.range)
  rw [ge]
  exact TargetSlots.thin h c s v φ.dual (φ.degree_dual.trans e) τ p.val

abbrev Chart (φ : Isogeny W.toAffine V.toAffine) (P : Finset Nat.Primes) :=
  ∀ p : ↥P, Slot φ (fp p.val)

theorem budget_aux {M : Nat.Primes → Type} [∀ p, AddCommGroup (M p)]
    (t : ∀ p : ↥P, ThinSlot (M p.val)) :
    Finite (∀ p : ↥P, M p.val) ∧ Nat.card (∀ p : ↥P, M p.val) ≤ Nat.card (↥P.powerset) := by
  have t (p : ↥P) : ∃ z : M p.val, ∀ y, y = 0 ∨ y = z := t p
  choose g k using t
  let u : (∀ p : ↥P, M p.val) → ↥P.powerset := fun f =>
    ⟨P.filter (fun p => ∃ hp : p ∈ P, f ⟨p,hp⟩ ≠ 0),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have mem (f : (∀ p : ↥P, M p.val)) (p : ↥P) : p.val ∈ (u f).val ↔ f p ≠ 0 := by
    simp [u,p.property]
  have i : Function.Injective u := by
    intro f g e
    funext p
    have z := (mem f p).symm.trans ((congrArg (fun U : ↥P.powerset => p.val ∈ U.val) e).to_iff.trans
      (mem g p))
    rcases k p (f p) with a|a <;> rcases k p (g p) with b|b
    · exact a.trans b.symm
    · exact a.trans (not_not.mp (mt z.mpr (not_not.mpr a))).symm
    · exact (not_not.mp (mt z.mp (not_not.mpr b))).trans b.symm
    · exact a.trans b.symm
  exact ⟨Finite.of_injective _ i,Nat.card_le_card_of_injective _ i⟩

omit [Fintype J] in
include h c s v e τ in
theorem budget :
    Finite (Chart φ P) ∧ Nat.card (Chart φ P) ≤ Nat.card (↥P.powerset) := by
  exact budget_aux P (M := fun p => Slot φ (fp p)) (fun p => small τ h c s v φ e p.val)

end ScalarPatch
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.ScalarPatchRows
public import CasselsArithmetic.ScalarPatchSmall
public import CasselsArithmetic.ScalarPatchUnpack
public import CasselsArithmetic.BinaryCountCover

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

local notation "L₀" => φ.selmerGroup (L := Loc) τ
local notation "R" => φ.dual.selmerGroup (L := Loc) τ

omit [Fintype J] in
include h c s v e in
theorem patches [Finite R] (cnt : Nat.card R ≤ Nat.card L₀)
    (enough : ∀ y : L₀, (∀ p ∈ P, φ.kerRes (τ (fp p)) y.val = 0) → y = 0)
    (keep : ∀ p : Nat.Primes, retained q p.val → p ∈ P)
    (a : (∀ pl, Raw φ pl)) (j : confined φ P a) (k : KilledBy φ τ e a) :
    ∃ z : rawKernel φ.dual, ∀ v, forget φ v ((a - diag φ τ z) v) = 0 := by
  obtain ⟨fin,b⟩ := budget τ h c s v φ e P
  let _ : Nonempty ↥P.powerset := ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  obtain ⟨g,i,f⟩ := products τ h c s v φ e P keep
  obtain ⟨t,u⟩ := BinaryCount.cover R (table φ τ e P)
    (table_two φ e P) (separates φ τ e P enough) b cnt g i
    (fun z => pack φ P (diag φ τ z))
    (fun w => zero_table φ τ e P _ (f w) (reciprocity φ τ e _))
    (fun w y => identical φ τ P (f w) (f y)) _ (zero_table φ τ e P a j k)
  refine ⟨g t,fun w => ?_⟩
  rw [Pi.sub_apply,map_sub,sub_eq_zero]
  exact (unpack φ P (f t) j u w).symm

end ScalarPatch
end
end CasselsRelations.Arith

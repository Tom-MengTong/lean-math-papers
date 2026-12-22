import CasselsArithmetic.MiddlePatchSupport
import CasselsArithmetic.LocalFactor
import CasselsArithmetic.BinaryCountTable
import CasselsArithmetic.ErrorCharacters

/-! At each place the local Weil cup gives a functional on Sel₂,
depending only on the class modulo the ordinary Kummer image.
At finite places it detects the entire local restriction. -/
noncomputable section
open CasselsRelations.Arith WeierstrassCurve WeierstrassCurve.Affine Classical
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourSelmer.Patch
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000
open Delta Plane LiftFour QuotientAddGroup
local notation "QZ" => AddCircle (1:ℚ)
local notation "ι" => ZMod.toRatAddCircle 2
local notation "F" => ZMod 2

def placeInv : (v : CasselsRelations.Arith.Place) → Br (Loc v) →+ QZ
  | .real => Delta.infinity
  | .finite p hp => let _ : Fact p.Prime := ⟨hp⟩; (invMap ℚ_[p]).toAddMonoidHom

private theorem binary_range {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B →+ QZ) (h : ∀ a b, (2:ℕ) • f a b = 0) :
    ∃ g : A →+ B →+ F, ∀ a b, ι (g a b) = f a b := by
  have e (a : A) (b : B) : ∃ x, ι x = f a b := by
    change f a b ∈ (ZMod.toRatAddCircle 2).range
    rw [ZMod.toRatAddCircle_range,AddSubgroup.torsionBy.nsmul_iff]
    exact h a b
  choose g hg using e
  let l (a : A) : B →+ F := AddMonoidHom.mk' (g a) (by
    intro b c
    apply ZMod.toRatAddCircle_injective 2
    rw [hg,map_add,map_add,hg,hg])
  refine ⟨AddMonoidHom.mk' l ?_,hg⟩
  intro a b
  apply AddMonoidHom.ext
  intro c
  apply ZMod.toRatAddCircle_injective 2
  change ι (g (a+b) c) = ι (g a c + g b c)
  rw [hg,map_add,map_add,hg,hg,AddMonoidHom.add_apply]

variable (X : WeierstrassCurve ℚ) [X.IsElliptic] (ρ : Places) (v : CasselsRelations.Arith.Place)
local notation "A" => X.selmerGroup (L:=Loc) ρ 2
local notation "L₀" => Loc v
local notation "K" => AddMonoidHom.range (ordMap X L₀)
local notation "C" => Coh (X⁄L₀) 2

abbrev Slot (X : WeierstrassCurve ℚ) [X.IsElliptic] (v : CasselsRelations.Arith.Place) :=
  Coh (X⁄(Loc v)) 2 ⧸ (ordMap X (Loc v)).range

abbrev forget : C →+ Slot X v := mk' K

theorem killed (x : Slot X v) : (2:ℕ) • x = 0 := by
  obtain ⟨a,rfl⟩ := mk'_surjective K x
  rw [←map_nsmul,nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) a,map_zero]

def viewLocal : A →+ K :=
  ((X.torsionRes (ρ v) 2).comp (X.selmerGroup (L:=Loc) ρ 2).subtype).codRestrict _
    (fun y => (X.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L:=Loc)
      ρ (two_unit ℚ)).mp y.property v)

def cupOnSlot : Slot X v →+ (A →+ QZ) :=
  let b := (X⁄L₀).torsionWeilBrauerPairing 2 (two_unit L₀)
  let f := localFactor b K K (fun _ h _ k => weil_kummer_zero (X⁄L₀) 2 (two_unit L₀) h k)
  (AddMonoidHom.compHom (placeInv v)).comp (f.compl₂ (viewLocal X ρ v))

theorem component_exists : ∃ g : Slot X v →+ (A →+ F),
    ∀ a y, ι (g a y) = cupOnSlot X ρ v a y := by
  refine @binary_range (Slot X v) ↥A inferInstance inferInstance (cupOnSlot X ρ v) ?_
  intro a y
  rw [←AddMonoidHom.smul_apply,←map_nsmul,killed,map_zero,AddMonoidHom.zero_apply]

def component : Slot X v →+ (A →+ F) := Classical.choose (component_exists X ρ v)

set_option maxRecDepth 12000 in
theorem component_spec (a : C) (y : A) :
    ι (component X ρ v (forget X v a) y) =
      placeInv v ((X⁄L₀).torsionWeilBrauerPairing 2 (two_unit L₀) a (X.torsionRes (ρ v) 2 y.val)) :=
  Classical.choose_spec (component_exists X ρ v) (forget X v a) y

set_option maxRecDepth 12000 in
theorem detects (p : Nat.Primes) (y : A) (h : ∀ a, component X ρ (fp p) a y = 0) :
    X.torsionRes (ρ (fp p)) 2 y.val = 0 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let _ : Algebra ℚ ℚ_[p.val] := DivisionRing.toRatAlgebra
  let V := X⁄ℚ_[p.val]
  let u := two_unit ℚ_[p.val]
  refine (map_eq_zero_iff (V.localTateWeilPairing 2 u)
    (V.localTateWeilPairing_bijective 2 u).injective).mp ?_
  apply AddMonoidHom.ext
  intro x
  apply ZMod.toRatAddCircle_injective 2
  refine (V.toRatAddCircle_localTateWeilPairing 2 u _ x).trans ?_
  refine (congrArg (invMap ℚ_[p.val]) (symmetric_weil V 2 u _ x)).trans ?_
  exact (component_spec X ρ (fp p) x y).symm.trans (congrArg (ZMod.toRatAddCircle 2) (h _))

#print axioms detects
end FourSelmer.Patch

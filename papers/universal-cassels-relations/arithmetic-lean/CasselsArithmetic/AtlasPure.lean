module

public import CasselsArithmetic.AtlasValue
public import CasselsArithmetic.CommonSelmer

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open QuotientAddGroup

def torsion {r : Row} (h : Good r D) (τ : Places) :
    (Xcurve r D).selmerGroup (L := Loc) τ 2 := by
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  exact ⟨(Xcurve r D).kummerMap 2 (two_unit ℚ) (rationalT r D),
    (Xcurve r D).kummerMap_mem_selmerGroup (L := Loc) τ _ _⟩

theorem order {r : Row} (h : Good r D) (τ : Places) :
    torsion h τ + torsion h τ = 0 := by
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  apply Subtype.ext
  change (Xcurve r D).kummerMap 2 (two_unit ℚ) (rationalT r D) +
    (Xcurve r D).kummerMap 2 (two_unit ℚ) (rationalT r D) = 0
  erw [← map_add,h.only_two.2.2.1,map_zero]

def line {r : Row} (h : Good r D) (τ : Places) :=
  pairSub (torsion h τ) (order h τ)

/-- We divide out only by the image of the rational 2-torsion. -/
theorem line_iff {r : Row} (h : Good r D) (τ : Places)
    (x : (Xcurve r D).selmerGroup (L := Loc) τ 2) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    x ∈ line h τ ↔ ∃ P : (Xcurve r D).toAffine.Point, P+P=0 ∧
      (Xcurve r D).kummerMap 2 (two_unit ℚ) P = x.val := by
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  change x = 0 ∨ x = torsion h τ ↔ _
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,zero_add _,map_zero _⟩
    exact ⟨_,h.only_two.2.2.1,rfl⟩
  rintro ⟨P,e,u⟩
  rcases h.only_two.2.2.2 P e with rfl|rfl
  · erw [map_zero] at u
    exact Or.inl (Subtype.ext u.symm)
  exact Or.inr (Subtype.ext u.symm)

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

omit [Fintype I]

theorem mark (i : I) :
    move t i (torsion (t.good t.ref) τ) = torsion (t.good i) τ := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  exact Subtype.ext (common_kummer (t.good t.ref) (t.good i) t.root)

abbrev Pure := S ⧸ line (t.good t.ref) τ

def project : S →+ Pure t := mk' _

def identify (i : I) : Pure t ≃+
    (Xcurve (b i) D).selmerGroup (L := Loc) τ 2 ⧸ line (t.good i) τ :=
  QuotientAddGroup.congr _ _ (move t i) (map_pair _ _ _ (mark t i))

theorem identify_apply (i : I) (x : S) :
    identify t i (project t x) = mk' _ (move t i x) := rfl

theorem onto : Function.Surjective (project t) := mk'_surjective _

theorem ann (i : I) (y : S) : native t i (torsion (t.good t.ref) τ) y = 0 := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  unfold native
  rw [mark]
  exact Absolute.points _ _ _ ⟨rationalT _ _,rfl⟩

end Atlas
end
end CasselsRelations.Arith

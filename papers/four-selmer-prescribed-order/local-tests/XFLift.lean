import XFDown

/-! A lifting criterion for marked classes suffices to identify
the entire kernel and to construct the first pairing in the sense
of the module MSDown. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
open FourSelmer.Tier
variable {ν : Bool} {l k : ℤ} {p d : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]
    (s : RowSize l k p d) (C : Covered τ σ ν l k p d)

include s C
theorem Covered.radical_iff
    (B : forms F (Two (model ν l k p d) τ σ))
    (V : ∀ x y, B.val x y = fullValue ν l k p d x y) :
    LiftTest τ σ ν l k p d ↔
      (sel (model ν l k p d) τ (fun _ : Unit => σ) 2).subtype ''
        (LinearMap.ker B.val : Set _) =
      down (model ν l k p d) '' (sel (model ν l k p d) τ (fun _ : Unit => σ) 4 : Set _) := by
  let W := model ν l k p d
  have e (x : Two W τ σ) : x ∈ LinearMap.ker B.val ↔ ∀ y, fullValue ν l k p d x y = 0 := by
    simp only [←V,LinearMap.mem_ker]
    exact ⟨fun g y => LinearMap.congr_fun g y,fun g => LinearMap.ext g⟩
  rw [C.lift_iff s]
  constructor
  · intro t
    apply Set.Subset.antisymm
    · rintro _ ⟨x,h,rfl⟩
      exact (t x).mpr ((e x).mp h)
    intro y h
    have hy := ((Tier.lift_iff W τ (fun _ : Unit => σ) (by norm_num) (by norm_num) y).mp h).1
    exact ⟨⟨y,hy⟩,(e _).mpr ((t _).mp h),rfl⟩
  intro h x
  rw [←e x]
  change x.val ∈ down W '' (sel W τ (fun _ : Unit => σ) 4 : Set _) ↔ _
  rw [←h]
  exact ⟨fun ⟨u,b,g⟩ => (show u = x from Subtype.ext g) ▸ b,fun b => ⟨x,b,rfl⟩⟩

theorem Covered.first (H : HasFullForm τ σ ν l k p d)
    (t : LiftTest τ σ ν l k p d) :
    ∃ D : FirstPair (model ν l k p d) τ (fun _ : Unit => σ),
      ∀ x y, D.B.val x y = fullValue ν l k p d x y := by
  obtain ⟨B,r,_⟩ := H
  exact ⟨⟨B,(C.radical_iff s B r).mp t⟩,r⟩

#print axioms Covered.radical_iff
#print axioms Covered.first
end FourSelmer.Pick

import XHRows

/-! Actual four-Selmer liftability is unchanged by translation by
a rational Kummer class. Thus a test on marked representatives suffices. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
open FourSelmer.Tier
variable {W : WeierstrassCurve ℚ} {τ : QFinPlaces} {σ : QRealPlace}

def Liftable (x : Two W τ σ) : Prop :=
  x.val ∈ (sel W τ (fun _ : Unit => σ) 4).map (down W)

lemma Liftable.of_sha_zero [W.IsElliptic] {x : Two W τ σ}
    (e : shaMap W τ (fun _ : Unit => σ) x = 0) :
    Liftable x :=
  (lift_iff W τ (fun _ : Unit => σ) (by norm_num) (by norm_num) _).mpr
    ⟨x.property,0,AddSubgroup.zero_mem _,(smul_zero _).trans (congrArg Subtype.val e).symm⟩

lemma Liftable.congr [W.IsElliptic] {x y : Two W τ σ}
    (g : x-y ∈ torsionPart _ τ σ) : Liftable x ↔ Liftable y := by
  have h := Liftable.of_sha_zero (torsionPart_zero _ τ σ _ g)
  let S := (sel W τ (fun _ : Unit => σ) 4).map (down W)
  change x.val-y.val ∈ S at h
  change x.val ∈ S ↔ y.val ∈ S
  constructor
  · intro u
    simpa only [sub_sub_cancel] using S.sub_mem u h
  intro v
  simpa only [sub_add_cancel] using S.add_mem h v

variable {ν : Bool} {l k : ℤ} {p d : ℕ} [(model ν l k p d).IsElliptic]

def LiftTest (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ)
    [(model ν l k p d).IsElliptic] : Prop :=
  ∀ u : markedSet τ σ ν l k p d, Liftable u.val ↔ ∀ v, pairingAt u v = 0

theorem Covered.lift_iff (C : Covered τ σ ν l k p d) (s : RowSize l k p d) :
    LiftTest τ σ ν l k p d ↔
    ∀ x : Two (model ν l k p d) τ σ, Liftable x ↔ ∀ y, fullValue ν l k p d x y = 0 := by
  constructor
  · intro t x
    obtain ⟨u,h⟩ := C x
    exact (Liftable.congr h).trans ((t u).trans (C.null_iff s h).symm)
  intro t u
  exact (t u.val).trans (C.null_iff s (cosetRep.self u))

#print axioms Liftable.of_sha_zero
#print axioms Liftable.congr
#print axioms Covered.lift_iff
end FourSelmer.Pick

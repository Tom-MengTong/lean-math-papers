import MXRead
import CVFamily

/-! A partial descent along positive divisors. The corresponding
classes need neither span the whole pure Selmer group nor be supplied
with a marking of it. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}

def Occurs (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (p : ℕ) (m : List ℕ) [(model ν l k p (twist m)).IsElliptic] : Prop :=
  ∀ I, admissibleSets p (affineValue l k p) m I →
    ∃ x : Two (model ν l k p (twist m)) τ σ,
      ProductClass (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p) m I x

structure PartialDescent (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ)
    (n p : ℕ) (m : List ℕ) where
  r : Space (nW (n+1) l k p m) (nY (n+1) l k p m) →ₗ[F] Two (model ν l k p (twist m)) τ σ
  B : forms F (Two (model ν l k p (twist m)) τ σ)

namespace PartialDescent
variable (f : PartialDescent τ σ ν l k n p m)

def frame : Frame (n+1) :=
  lay (n+1) (width l k p) p (affineValue l k p) m
    ⟨LinearMap.BilinForm.comp f.B.val f.r f.r,fun x => f.B.property (f.r x)⟩

lemma aligned : Aligned (width l k p) p (affineValue l k p) m f.frame :=
  laid_out _

abbrev basisClass (x : WVec n l k p m) (y : YVec n l k p m) :=
  f.r (x,y)

theorem entries (x x' : WVec n l k p m) (y y' : YVec n l k p m) :
    f.frame.B.val (x,y) (x',y') = f.B.val (f.basisClass x y) (f.basisClass x' y') := rfl

variable [(model ν l k p (twist m)).IsElliptic]

def Named : Prop :=
  ∀ x : Space f.frame.a f.frame.b,
    ProductClass (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
      m (supportsOf (width l k p) (affineValue l k p) m f.frame x) (f.r x)

def Comparison : Prop :=
  Tangent (2*twist m*leftShift ν l p) (2*twist m*rightShift ν l k p)
    (W:=model ν l k p (twist m)) (τ:=τ) (σ:=σ) f.B

end PartialDescent

theorem restrict_pairing (n : ℕ) [(model ν l k p (twist m)).IsElliptic]
    (s : RowSize l k p (twist m)) (nd : m.Nodup) (L : Occurs τ σ ν l k p m)
    (B : forms F (Two (model ν l k p (twist m)) τ σ)) :
    ∃ f : PartialDescent τ σ ν l k n p m, f.Named ∧ f.B = B := by
  let d := lay (n+1) (width l k p) p (affineValue l k p) m 0
  have a : Aligned (width l k p) p (affineValue l k p) m d := laid_out _
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  have e := Family.separated hd hp hm (s.sum ν)
  choose r hr using fun x => L _ (a.sets_ok s.free rfl x)
  have add (x y : Space d.a d.b) : r (x+y) = r x + r y := by
    obtain ⟨h,g⟩ := a.labels nd x y
    exact Represents.combine e (hr x) (hr y) (hr (x+y)) h g
  exact ⟨⟨AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' r add), B⟩,hr,rfl⟩

#print axioms restrict_pairing
end FourSelmer.Pick

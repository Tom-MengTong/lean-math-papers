import ITLabel

/-! Intrinsic marked classes in the actual Selmer group. Membership
uses the Kummer triple for two positive divisors and the congruence
conditions on those divisors. There is no list of primes in the type. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h D : ℕ} {m : List ℕ} {Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}

def carries (ν : Bool) (l k : ℤ) (p D : ℕ) [(model ν l k p D).IsElliptic]
    (x : Two (model ν l k p D) τ σ) (L : LabelPair) : Prop :=
  admissibleLabel p (affineValue l k p) D L ∧
    let A := (modulus L.1 : ℚ)
    let B := (modulus L.2 : ℚ)
    Represents x (2*(D:ℚ)*leftShift ν l p) (2*(D:ℚ)*rightShift ν l k p) (A*B) B A

def markedSet (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p D : ℕ)
    [(model ν l k p D).IsElliptic] : Set (Two (model ν l k p D) τ σ) :=
  {x | ∃ L, carries ν l k p D x L}

def nameOf [(model ν l k p D).IsElliptic] (x : markedSet τ σ ν l k p D) : LabelPair :=
  Classical.choose (show ∃ L, carries ν l k p D x.val L from x.property)

lemma nameOf_spec [(model ν l k p D).IsElliptic] (x : markedSet τ σ ν l k p D) :
    carries ν l k p D x.val (nameOf x) :=
  Classical.choose_spec (show ∃ L, carries ν l k p D x.val L from x.property)

def pairingAt [(model ν l k p D).IsElliptic] (x y : markedSet τ σ ν l k p D) : Bit :=
  tangentValue (2*(D:ℚ)*leftShift ν l p) (2*(D:ℚ)*rightShift ν l k p) (nameOf x) (nameOf y)

def nullSet (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p D : ℕ)
    [(model ν l k p D).IsElliptic] :=
  {x : markedSet τ σ ν l k p D // ∀ y, pairingAt x y = 0}

variable [(model ν l k p (twist m)).IsElliptic] (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q)
  (s : RowSize l k p (twist m)) (a : Aligned (width l k p) p (affineValue l k p) m d)
  (f : Atlas τ σ ν l k p m d)
include H hm s a f

lemma Atlas.carries (x : Space d.a d.b) :
    Pick.carries ν l k p (twist m) (f.map x)
      (addresses (width l k p) (affineValue l k p) m d x) :=
  ⟨Aligned.label_ok H hm s.free rfl a x, f.named x⟩

lemma Atlas.lift {y : Two (model ν l k p (twist m)) τ σ} {L : LabelPair}
    (u : Pick.carries ν l k p (twist m) y L) :
    ∃ x, f.map x = y ∧ addresses (width l k p) (affineValue l k p) m d x = L := by
  obtain ⟨x,rfl⟩ := Aligned.label_onto H hm s.free rfl a u.1
  obtain ⟨hd,hp,hM⟩ := s.shifts ν
  have e := Family.separated hd hp hM (s.sum ν)
  exact ⟨x,ProductClass.unique (f.named x) u.2 e,rfl⟩

theorem Atlas.unique_label {y : Two (model ν l k p (twist m)) τ σ} {L J : LabelPair}
    (u : Pick.carries ν l k p (twist m) y L) (v : Pick.carries ν l k p (twist m) y J) :
    L = J := by
  obtain ⟨x,hx,rfl⟩ := Atlas.lift H hm s a f u
  obtain ⟨w,hw,rfl⟩ := Atlas.lift H hm s a f v
  rw [f.inj (hx.trans hw.symm)]

theorem Atlas.range :
    Set.range f.map = markedSet τ σ ν l k p (twist m) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,Atlas.carries H hm s a f x⟩
  rintro ⟨L,u⟩
  obtain ⟨x,r,_⟩ := Atlas.lift H hm s a f u
  exact ⟨x,r⟩

def Atlas.classes : Space d.a d.b ≃ markedSet τ σ ν l k p (twist m) :=
  Equiv.ofBijective (fun x => ⟨f.map x,_,Atlas.carries H hm s a f x⟩)
    ⟨fun _ _ e => f.inj (congrArg Subtype.val e),by
      intro x
      obtain ⟨y,r,_⟩ := Atlas.lift H hm s a f (nameOf_spec x)
      exact ⟨y,Subtype.ext r⟩⟩

theorem Atlas.names (x : Space d.a d.b) :
    nameOf (Atlas.classes H hm s a f x) =
      addresses (width l k p) (affineValue l k p) m d x :=
  Atlas.unique_label H hm s a f (nameOf_spec _) (Atlas.carries H hm s a f x)

#print axioms Atlas.unique_label
#print axioms Atlas.range
#print axioms Atlas.classes
#print axioms Atlas.names
end FourSelmer.Pick

import EVInject
import EVGeometry
import EVTable

/-! A marked subspace in the genuine two-Selmer group. Its definition
does not involve a pairing or any of the character expansions. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]

structure Atlas (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p : ℕ)
    (m : List ℕ) (d : Frame (n+1)) [(model ν l k p (twist m)).IsElliptic] where
  map : Space d.a d.b →ₗ[F] Two (model ν l k p (twist m)) τ σ
  inj : Function.Injective map
  named : ∀ x, ProductClass (Urow ν l p m) (Vrow ν l k p m) m
    (supportsOf (width l k p) (affineValue l k p) m d x) (map x)

lemma has_chart (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
    (s : RowSize l k p (twist m)) (a : Aligned (width l k p) p (affineValue l k p) m d)
    (L : Occurs τ σ ν l k p m) : Nonempty (Atlas τ σ ν l k p m d) := by
  obtain ⟨hd,hp,hM⟩ := s.shifts ν
  have e := Family.separated hd hp hM (s.sum ν)
  choose r hr using fun x => L _ (a.sets_ok s.free rfl x)
  have add (x y : Space d.a d.b) : r (x+y) = r x + r y := by
    obtain ⟨b,g⟩ := a.labels (pairwise_distinct z.pool.basic hm) x y
    exact Represents.combine e (hr x) (hr y) (hr (x+y)) b g
  let f := AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' r add)
  exact ⟨f,names_injective e z.pool hm a s.free rfl f hr,hr⟩

abbrev wAddress (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) (x : Bits (Fin d.a)) :=
  modulus (wSupport (width l k p) (affineValue l k p) m d.left x)
abbrev yAddress (l k : ℤ) (p : ℕ) (m : List ℕ) (d : Frame (n+1)) (x : Bits (Fin d.b)) :=
  modulus (ySupport (width l k p) (affineValue l k p) m d.right x)

variable (f : Atlas τ σ ν l k p m d)
lemma Atlas.W (x : Bits (Fin d.a)) :
    let A := wAddress l k p m d x
    Represents (f.map (x,0)) (Urow ν l p m) (Vrow ν l k p m) A 1 A := by
  have t := f.named (x,0)
  dsimp only [ProductClass] at t
  erw [supportsOf_left,label_empty,Nat.cast_one,mul_one] at t
  exact t

lemma Atlas.Y (x : Bits (Fin d.b)) :
    let A := yAddress l k p m d x
    Represents (f.map (0,x)) (Urow ν l p m) (Vrow ν l k p m) A A 1 := by
  have t := f.named (0,x)
  dsimp only [ProductClass] at t
  erw [supportsOf_right,label_empty,Nat.cast_one,one_mul] at t
  exact t

lemma wAddress_basis (i : Fin d.a) : wAddress l k p m d (Pi.basisFun Bit _ i) =
    point (width l k p) (affineValue l k p) m (d.left i) := by
  rw [wAddress,basic_W,modulus,prod_singleton]

lemma Atlas.basis (i : Fin d.a) :
    let q := point (width l k p) (affineValue l k p) m (d.left i)
    Represents (f.map (Pi.basisFun Bit _ i,0)) (Urow ν l p m) (Vrow ν l k p m) q 1 q := by
  dsimp only
  rw [←wAddress_basis]
  exact f.W _

#print axioms has_chart
#print axioms Atlas.basis
end FourSelmer.Pick

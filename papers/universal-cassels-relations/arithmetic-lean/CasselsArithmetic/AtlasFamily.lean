module

public import CasselsArithmetic.AtlasBasis
public import CasselsArithmetic.AtlasThree
public import CasselsArithmetic.SharedPairing

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
set_option Elab.async false
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 30000


/-- Existence of four-torsion cocycles is independent of any count or
prescription. It will be supplied by lifting via the two rational lines. -/
def Lifts (o : Old P) (b : I → Row) (τ : Places) : Prop :=
  ∀ (D : ℕ), Admissible o D → ∀ i, ∀ h : Good (b i) D,
    let _ : (Xcurve (b i) D).IsElliptic := h.elliptic.2
    Absolute.Complete (Xcurve (b i) D) τ

def packet (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))
    (j : I) (hg : g^2 = 5) (τ : Places)
    (lifts : Lifts o b τ) (ad : Admissible o D) : Data o b D g τ :=
  ⟨j,hg,c,w,ad,fun i => good_certified (c i) ad.1,
    fun i => lifts D ad i (good_certified (c i) ad.1)⟩

/-- Full coordinates adapted to the two isogeny directions. This does
not prescribe any values of the target pairing, or of its sums.
We retain the common isogeny pairing and its actual radical. -/
def Adapted (t : Data o b D g τ) {n r : ℕ}
    (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
    (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2) : Prop :=
  Basis t A B ∧ ∃ (L : Tail n P) (f : Site n P → ℕ) (a : Vec r →ₗ[F] Vec n),
    Aligned o L f D ∧ Function.Injective a ∧
    OnK (q := f) t (colK L) A ∧ OnH (q := f) t (colH L a) B ∧
    ∃ G : Alt n, Plane.Common o L f D τ G ∧ LinearMap.ker G.val = LinearMap.range a

def display (o : Old P) (b : I → Row) (j : I) (g : Closure) (τ : Places) :
    Family (I → F) :=
  fun n r D Z => ∃ t : Data o b D g τ, t.ref = j ∧
    ∃ (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
      (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2),
      Adapted t A B ∧ Z = table t A B

abbrev actual (o : Old P) (b : I → Row) (j : I) (g : Closure) (τ : Places) :=
  inClass o (display o b j g τ)

end Atlas
end
end CasselsRelations.Arith

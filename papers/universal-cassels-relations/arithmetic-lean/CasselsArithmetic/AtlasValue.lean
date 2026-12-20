module

public import CasselsArithmetic.MarkedCupSelmer
public import CasselsArithmetic.AbsolutePair
public import CasselsArithmetic.TraceCriteria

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

/-- A fixed list at a fixed twist. The global lifting witness concerns
only the reference divisibility problem on each separate curve. -/
structure Data (o : Old P) (b : I → Row) (D : ℕ) (g : Closure) (τ : Places) where
  ref : I
  root : g^2 = 5
  cert : ∀ i, Certified (b i) o.d
  cv : ∀ i, covered o (b i)
  adm : Admissible o D
  good : ∀ i, Good (b i) D
  complete : ∀ i, let _ : (Xcurve (b i) D).IsElliptic := (good i).elliptic.2
                  Absolute.Complete (Xcurve (b i) D) τ

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

def move (i : I) : S ≃+ WeierstrassCurve.selmerGroup (Xcurve (b i) D) (L := Loc) τ 2 := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  exact MarkedCup.carry (t.good t.ref) (t.good i) t.root t.adm (t.cert t.ref) (t.cert i)
    (t.cv t.ref) (t.cv i) τ

omit [Fintype I] in
theorem reference (x : S) : move t t.ref x = x := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  exact MarkedCup.carry_self (t.good t.ref) t.root t.adm (t.cert t.ref) (t.cv t.ref) τ x

def native (i : I) (x y : S) : F := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  exact Absolute.pairing (t.complete i) (move t i x) (move t i y)

omit [Fintype I] in
theorem left (i : I) (x y z : S) :
    native t i (x+y) z = native t i x z + native t i y z := by
  unfold native
  rw [map_add,map_add,AddMonoidHom.add_apply]

omit [Fintype I] in
theorem right (i : I) (x y z : S) :
    native t i z (x+y) = native t i z x + native t i z y := by
  unfold native
  rw [map_add,map_add]

omit [Fintype I] in
theorem diag (i : I) (x : S) : native t i x x = 0 := by
  let _ : (Xcurve (b i) D).IsElliptic := (t.good i).elliptic.2
  exact Absolute.alternating (t.complete i) rfl rfl _

def atPair (x y : S) : (I → F) →ₗ[F] F :=
  ∑ i, native t i x y • LinearMap.proj i

theorem atPair_apply (x y : S) (u : U) :
    atPair t x y u = ∑ i : Trace.Pick u, native t i.val x y := by
  rw [← Trace.sum_active u (fun i => native t i x y)]
  simp [atPair,LinearMap.sum_apply,smul_eq_mul,mul_comm]

theorem atPair_unit (x y : S) (i : I) : atPair t x y (Pi.single i 1) = native t i x y := by
  simp [atPair,LinearMap.sum_apply,Pi.single_apply]

end Atlas
end
end CasselsRelations.Arith

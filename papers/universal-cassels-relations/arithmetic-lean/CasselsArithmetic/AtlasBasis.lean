module

public import CasselsArithmetic.AtlasPure
public import CasselsArithmetic.AtlasSections
public import CasselsArithmetic.AtlasTable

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

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

variable {n r : ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)

open QuotientAddGroup LinearMap

/-- The two sections together are coordinates on the entire pure
group. In particular they are not merely an independent subfamily. -/
def Basis : Prop := Function.Bijective ((project t).comp (A.coprod B))

omit [Fintype I] in
theorem Basis.size (e : Basis t A B) : Nat.card (Pure t) = 2^(n+r) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ e),Nat.card_prod,pow_add]
  simp [Vec,Nat.card_eq_fintype_card,ZMod.card]

section
variable {m : ℕ} (e : m = 2)

def torsionAt : (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ m := by
  let _ : (Xcurve (b t.ref) D).IsElliptic := (t.good t.ref).elliptic.2
  let u : IsUnit (m:ℚ) := by rw [e];exact two_unit ℚ
  exact ⟨(Xcurve (b t.ref) D).kummerMap _ u (rationalT _ _),
    (Xcurve (b t.ref) D).kummerMap_mem_selmerGroup (L := Loc) τ u _⟩

omit [Fintype I]
theorem torsionAt_order : torsionAt t e + torsionAt t e = 0 := by
  subst m
  exact order (t.good t.ref) τ

theorem change_degree
    (a : Vec n →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ m)
    (d : Vec r →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ m)
    (h : Function.Bijective (((mk' (pairSub _ (torsionAt_order t e))).comp a).coprod
      ((mk' (pairSub _ (torsionAt_order t e))).comp d))) :
    Basis t ((toOrdinary τ e).comp a) ((toOrdinary τ e).comp d) := by
  subst m
  exact h
end

variable {n r : ℕ} {L : Tail n P} {f : Site n P → ℕ}
    [(Xcurve (b t.ref) D).IsElliptic]
    [(model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic]
    (z : Chart (b t.ref) D τ L f (t.good t.ref))
    {a : Vec r →ₗ[F] Vec n}
    {y : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ z.ψ.dual.degree}

omit [Fintype I] in
theorem basis (e : Function.Bijective (z.left.coprod (z.quot.comp y))) :
    Basis t (baseK z) (baseH z y) :=
  change_degree t z.degree z.into y e

end Atlas
end
end CasselsRelations.Arith

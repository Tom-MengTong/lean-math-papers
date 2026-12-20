module

public import CasselsArithmetic.CoordinatePrimary
public import CasselsArithmetic.AtlasFamily

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Coordinate
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open Atlas GlobalTag

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

open Flexible
variable (s : Split D q l)
local notation "G" => t.good t.ref

variable {n r : ℕ} {L : Tail n P} {f j : Site n P → ℕ}
  (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  (B : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2)
  {a : Vec r →ₗ[F] Vec n}
  (d : Split D f j)
local notation "pK" => AddMonoidHom.comp (Atlas.project t) A
local notation "pH" => AddMonoidHom.comp (Atlas.project t) B

omit [Fintype I]
theorem left_zero (k : OnK (q := f) t (colK L) A) (x : Vec n) :
    alpha t d (pK x) = 0 := by
  let _ : (X).IsElliptic := (G).elliptic.2
  refine label_eq t d (A x) _ ?_
  refine ⟨⟨1,by simp [scalar,mag,sign],?_⟩,(d.sp.target_passes _).mpr fun v => map_zero _⟩
  simpa [value] using (k.tag x).zero

theorem right_read (k : OnH (q := f) t (colH L a) B) (x : Vec r) :
    alpha t d (pH x) = colH L a x :=
  label_eq t d (B x) _ ⟨k.tag x,k.ok x⟩

/-- For every adapted basis the actual primary map has the asserted
kernel and image. In particular the mixed block is evaluated on the
kernel and quotient of the same map. -/
theorem sequence (e : Atlas.Basis t A B)
    (k : OnK (q := f) t (colK L) A) (v : OnH (q := f) t (colH L a) B)
    (i : Function.Injective a) :
    Function.Injective (pK) ∧ Function.Exact (pK) (alpha t d) ∧
    (alpha t d).range = (colH L a).range := by
  have exhaust (z : Pure t) : ∃ x y, pK x + pH y = z := by
    obtain ⟨⟨x,y⟩,e⟩ := e.2 z
    exact ⟨x,y,(map_add (Atlas.project t) (A x) (B y)).symm.trans e⟩
  have u (x y) : alpha t d (pK x + pH y) = colH L a y := by
    rw [map_add,left_zero t A d k,right_read t B d v,zero_add]
  refine ⟨?_,?_,?_⟩
  · intro x y h
    let Z := (Atlas.project t).comp (A.coprod B)
    have eq : Z (x,0) = Z (y,0) := by
      change Atlas.project t (A x + B 0) = Atlas.project t (A y + B 0)
      rw [map_zero,add_zero,add_zero]
      exact h
    exact congrArg Prod.fst (e.1 eq)
  · intro z
    constructor
    · intro hz
      obtain ⟨x,y,rfl⟩ := exhaust z
      have eq := (u x y).symm.trans hz
      have j := embed_inj L (show embed L (a y,0) = embed L 0 from eq.trans (map_zero _).symm)
      have yz := i ((congrArg Prod.fst j).trans (map_zero _).symm)
      exact ⟨x,by rw [yz,map_zero,add_zero]⟩
    rintro ⟨x,rfl⟩
    exact left_zero t A d k x
  · ext w
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨x,y,rfl⟩ := exhaust z
      exact ⟨y,(u x y).symm⟩
    rintro ⟨y,rfl⟩
    exact ⟨pH y,right_read t B d v y⟩

end Coordinate
end
end CasselsRelations.Arith

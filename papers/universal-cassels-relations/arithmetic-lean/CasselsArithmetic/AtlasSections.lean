module

public import CasselsArithmetic.GlobalTagChart

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {P : Type} [Fintype P] {o : Old P} {n r D : ℕ} {L : Tail n P}
    {q : Site n P → ℕ} {b : Row} {τ : Places} {h : Good b D}
    [(Xcurve b D).IsElliptic] [(model (coeffA b D) (coeffB b D)).IsElliptic]
    (z : Chart b D τ L q h) {a : Vec r →ₗ[F] Vec n}
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve b D) (L := Loc) τ 2
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

omit [(Xcurve b D).IsElliptic] [(model (coeffA b D) (coeffB b D)).IsElliptic] in
def toOrdinary (τ : Places) {m : ℕ} (e : m = 2) :
    (Xcurve b D).selmerGroup (L := Loc) τ m →+
    (Xcurve b D).selmerGroup (L := Loc) τ 2 := by
  subst m
  exact AddMonoidHom.id _

omit [(Xcurve b D).IsElliptic] [(model (coeffA b D) (coeffB b D)).IsElliptic] in
theorem toOrdinary_apply {m : ℕ} (e : m = 2)
    (x : (Xcurve b D).selmerGroup (L := Loc) τ m) :
    toOrdinary τ e x = Delta.toTwo τ e x := by
  subst m
  rfl

def baseK : Vec n →+ S := (toOrdinary τ z.degree).comp z.into
def baseH (l : Vec r →+ (Xcurve b D).selmerGroup (L := Loc) τ z.ψ.dual.degree) :
    Vec r →+ S := (toOrdinary τ z.degree).comp l

theorem baseK_tag (x : Vec n) :
    GlobalTag.Secondary (baseK z x).val (sourceRep q L x) := by
  rw [baseK,AddMonoidHom.comp_apply,toOrdinary_apply]
  exact GlobalTag.left_tag z x

theorem baseH_tag {l} (e : z.Above a l) (x : Vec r) :
    GlobalTag.Primary (baseH z l x).val (targetRep q L (a x)) := by
  rw [baseH,AddMonoidHom.comp_apply,toOrdinary_apply]
  exact GlobalTag.right_tag z e x

def colK (L : Tail n P) : Vec n →+ Column n P where
  toFun x := embed L (0,x)
  map_zero' := by exact map_zero (embed L)
  map_add' x y := by
    rw [← map_add];simp

def colH (L : Tail n P) (a : Vec r →ₗ[F] Vec n) : Vec r →+ Column n P where
  toFun x := embed L (a x,0)
  map_zero' := by rw [map_zero];exact map_zero (embed L)
  map_add' x y := by
    rw [← map_add];simp

omit [(Xcurve b D).IsElliptic] [(model (coeffA b D) (coeffB b D)).IsElliptic]
theorem colK_pass (al : Aligned o L q D) (x : Vec n) :
    passes D q (colK L x) (dot (eps ∘ q) (colK L x)) 1 :=
  (split_spaces al _).2.mpr ⟨x,rfl⟩

theorem colH_pass (al : Aligned o L q D) (x : Vec r) :
    passes D q (colH L a x) 0 0 :=
  (split_spaces al _).1.mpr ⟨a x,rfl⟩

end Atlas
end
end CasselsRelations.Arith

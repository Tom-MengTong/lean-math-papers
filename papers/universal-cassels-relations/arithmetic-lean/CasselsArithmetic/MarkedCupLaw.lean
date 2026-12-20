module

public import CasselsArithmetic.MarkedCupProfile
public import CasselsArithmetic.MarkedCupSelmer
public import CasselsArithmetic.AbsolutePair

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MarkedCup
open Primes CasselsRelations.Frame Delta
variable {r s : Row} {D : ℕ} {g : Closure}
  [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {o : Old I}
  (h : Good r D) (k : Good s D) (hg : g^2 = 5)
  (a : Admissible o D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s) (τ : Places)
local notation "X" => Xcurve r D
local notation "Y" => Xcurve s D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "T" => WeierstrassCurve.selmerGroup (Xcurve s D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) (WeierstrassCurve.TorsionCoeff (Xcurve r D) 2)
local notation "m" => rows h k hg
local notation "toQZ" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

/-- A common global cocycle has zero differential on both curves, and the
difference of its local summands is exactly the relative Kummer symbol. -/
theorem subtract (u : Absolute.Complete X τ) (u' : Absolute.Complete Y τ)
    (x y : S) :
    EveryPlace.change h k hg a c b v w τ x y =
      Absolute.pairing u x y - Absolute.pairing u'
        (carry h k hg a c b v w τ x) (carry h k hg a c b v w τ y) := by
  obtain ⟨z,t,f,d,hx,hy,i,r⟩ := Absolute.spec u x y
  obtain ⟨e,l,j⟩ := profile h k hg a c b v w τ hx hy i
  have hx' := carry_class h k hg a c b v w τ x hx
  have hy' := carry_class h k hg a c b v w τ y hy
  have e' : toQZ (Absolute.value u' (carry h k hg a c b v w τ x)
      (carry h k hg a c b v w τ y)) = Delta.total e :=
    Absolute.read u' ⟨_,_,push m f,e,hx',hy',l,rfl⟩
  apply EveryPlace.determines
  refine ⟨_,j,?_⟩
  rw [← total_sub (Absolute.support τ hy i) (Absolute.support τ hy' l),r,← e',map_sub]
  rfl

theorem change_alternating (u : Absolute.Complete X τ) (u' : Absolute.Complete Y τ)
    (x : S) : EveryPlace.change h k hg a c b v w τ x x = 0 := by
  rw [subtract h k hg a c b v w τ u u',Absolute.alternating _ rfl rfl,
    Absolute.alternating _ rfl rfl,sub_self]

end MarkedCup
end
end CasselsRelations.Arith

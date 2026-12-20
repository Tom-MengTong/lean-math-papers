module

public import CasselsArithmetic.ResponseRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Response
open Survey GlobalTag SmallPlace FixedTwist Blocks42
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  {g : Closure} [(Xcurve r D).IsElliptic] [∀ i, (Xcurve (b i) D).IsElliptic]
  (u : Setup r b D o q l) (h : Good r D) (hg : g^2 = 5)
  (w : ∀ i, Good (b i) D) (τ : Places)
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "d" => response u h hg w τ
local notation "ε" => eps ∘ q
local notation "V" => vec o q
local notation "V'" => barVec o q
local notation "N" => LocalEight.N o b
local notation "W" => LocalEight.W o b
local notation "H" => Trace.H o b
variable {m : ℤ} (j : (∏ i, (b i).N) = m^2) (z : Trace.H o b = 0)

variable {C : Type} [AddCommGroup C] (p : C →+ (J → F))
  (L : C →+ WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2)
  (alt : ∀ x, response u h hg w τ (L x) (L x) = 0)
local notation "f" => fun x y => d (L x) (L y)

omit [Fintype J] in
theorem ad (x y z : C) : d (L (x+y)) (L z) = d (L x) (L z) + d (L y) (L z) := by
  rw [map_add,plus_left]
include alt
omit [Fintype J] in
theorem sym (x y : C) : d (L x) (L y) = d (L y) (L x) := by
  have t := alt (x+y)
  rw [map_add,plus_left,plus_right,plus_right,alt,alt,zero_add,add_zero] at t
  exact add_right_cancel (t.trans (twice _).symm)

variable [DecidableEq J]
theorem kk (tag : ∀ x, Secondary (L x).val (Primes.scalar q (dot ε (p x)) 0 (p x)))
    (ok : ∀ x, passes D q (p x) (dot ε (p x)) 1) (x y : C) :
    d (L x) (L y) = ∑ i, N i * pair (V' i) (V' i) (p x) (p y) :=
  from_zero_sign ε p V' N (LocalEight.signo b Row.N) f
    (ad u h hg w τ L) (sym u h hg w τ L alt) alt
    (fun x y => silent u.sp _ _ (.inl ⟨ok x,ok y⟩))
    (fun x y => raw_kk u h hg w τ (tag x) (tag y)) x y

include j z in
theorem hh (tag : ∀ x, Primary (L x).val (Primes.scalar q 0 0 (p x)))
    (ok : ∀ x, passes D q (p x) 0 0) (x y : C) :
    d (L x) (L y) = ∑ i, W i * pair (V i) (V i) (p x) (p y) :=
  from_zero_sign ε p V W (LocalEight.signo b Row.W + dot W (eps ∘ o.p)) f
    (ad u h hg w τ L) (sym u h hg w τ L alt) alt
    (fun x y => silent u.sp _ _ (.inr ⟨ok x,ok y⟩))
    (fun x y => raw_hh u h hg w τ j z (tag x) (tag y)) x y

end Response
end
end CasselsRelations.Arith

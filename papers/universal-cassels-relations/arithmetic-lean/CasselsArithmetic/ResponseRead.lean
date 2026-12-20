module

public import CasselsArithmetic.SurveyResponse
public import CasselsArithmetic.SmallPlacePlane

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

variable {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2} {a a' : J → F}
local notation "Kx" => Secondary x.val (Primes.scalar q (dot (eps ∘ q) a) 0 a)
local notation "Ky" => Secondary y.val (Primes.scalar q (dot (eps ∘ q) a') 0 a')
local notation "Hx" => Primary x.val (Primes.scalar q 0 0 a)
local notation "Hy" => Primary y.val (Primes.scalar q 0 0 a')

theorem raw_kk (i : Kx) (i' : Ky) (s : dot ε a = 0) :
    d x y = localSum V' N ε (LocalEight.signo b Row.N) a a' := by
  obtain ⟨t,T⟩ := Survey.table u h hg w τ x y
  exact ZMod.toRatAddCircle_injective 2 (T.symm.trans (t.kk u i i' s))

include j
theorem kh (i : Kx) (i' : Hy) :
    d x y = ∑ p, H p * pair (V' p) (V p) a a' := by
  obtain ⟨t,T⟩ := Survey.table u h hg w τ x y
  exact FixedTwist.kh (ZMod.toRatAddCircle_injective 2 (T.symm.trans (t.kh u j i i')))

include z
theorem raw_hh (i : Hx) (i' : Hy) (s : dot ε a = 0) :
    d x y = localSum V W ε (LocalEight.signo b Row.W + dot W (eps ∘ o.p)) a a' := by
  obtain ⟨t,T⟩ := Survey.table u h hg w τ x y
  exact ZMod.toRatAddCircle_injective 2 (T.symm.trans (t.hh u j z i i' s))

end Response
end
end CasselsRelations.Arith

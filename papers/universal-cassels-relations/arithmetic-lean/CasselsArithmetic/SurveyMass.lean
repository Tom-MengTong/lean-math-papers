module

public import CasselsArithmetic.SurveyMoving
public import CasselsArithmetic.SurveyOld
public import CasselsArithmetic.SurveyTotal
public import CasselsArithmetic.FixedTwistBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  {g : Closure} [(Xcurve r D).IsElliptic] [∀ i, (Xcurve (b i) D).IsElliptic]
  {h : Good r D} {w : ∀ i, Good (b i) D} {hg : g^2 = 5} {τ : Places}
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable (u : Setup r b D o q l)
    {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}
    (t : Table h hg w τ x y)
local notation "xs" => fun v => Delta.localRep (τ v) t.ξ
local notation "ys" => fun v => Delta.localRep (τ v) t.ζ
local notation "cs" => fun v i => t.c i v
local notation "ref₈" => eight h h hg
local notation "rows₈" => fun i => eight h (w i) hg

open GlobalTag
variable {a a' : J → F} {m : ℤ} (j : (∏ i, (b i).N) = m^2)
    (jf : Trace.InField b 1) (z : Trace.H o b = 0)
local notation "Kx" => Secondary x.val (Primes.scalar q (dot (eps ∘ q) a) 0 a)
local notation "Ky" => Secondary y.val (Primes.scalar q (dot (eps ∘ q) a') 0 a')
local notation "Hx" => Primary x.val (Primes.scalar q 0 0 a)
local notation "Hy" => Primary y.val (Primes.scalar q 0 0 a')
include u

open FixedTwist Blocks42
local notation "ε" => eps ∘ q
local notation "V" => vec o q
local notation "V'" => barVec o q
local notation "N" => LocalEight.N o b
local notation "W" => LocalEight.W o b
local notation "H" => Trace.H o b

theorem Table.kk (i : Kx) (i' : Ky) (s : dot ε a = 0) :
    (∑ k, Delta.total (t.c k)) =
      into (localSum V' N ε (LocalEight.signo b Row.N) a a') :=
  t.add_up u
    (moving := fun p => LocalEight.left o b (q p) * (a p * a' p))
    (outer := fun p => dot (fun i => nb (q i) p) a * dot (fun i => nb (q i) p) a')
    (coeff := fun p => ∑ c, Trace.M p (b c))
    (t.kernel_real u i s) (t.kernel_two u i) (t.kernel_five u i)
    (fun _ _ d e => t.kernel_inert u d e i) (t.moving_kk u i i')
    (fun _ _ d e f => t.old_kk u d e f i i')
    (fun _ _ d e f => (u.absent d e f).1)

include j
theorem Table.kh (i : Kx) (i' : Hy) :
    (∑ k, Delta.total (t.c k)) =
      into (dot (character o q H) (a*a') + ∑ p, H p * (dot (V' p) a * dot (V p) a')) :=
  t.add_up u
    (moving := fun p => LocalEight.linear o H (q p) * (a p * a' p))
    (outer := fun p => dot (fun i => nb (q i) p) a * dot (nb p ∘ q) a')
    (coeff := fun p => ∑ c, Trace.orient p (b c))
    (t.real u j) (t.kernel_two u i) (t.kernel_five u i)
    (fun _ _ d e => t.kernel_inert u d e i) (t.moving_kh u j i i')
    (fun _ _ d e f => t.old_kh u j d e f i i')
    (fun _ _ d e f => (u.absent d e f).2.1)

include z
theorem Table.hh (i : Hx) (i' : Hy) (s : dot ε a = 0) :
    (∑ k, Delta.total (t.c k)) =
      into (localSum V W ε (LocalEight.signo b Row.W + dot W (eps ∘ o.p)) a a') := by
  have f := u.middle j z
  have k := t.add_up u
    (moving := fun p => LocalEight.right o b (q p) * (a p * a' p))
    (outer := fun p => dot (nb p ∘ q) a * dot (nb p ∘ q) a')
    (coeff := fun p => ∑ c, Trace.W p (b c))
    (t.real u j) (t.primary_two u j f i s) (t.five u j f)
    (fun _ _ d e => t.inert u j f d e) (t.moving_hh u j z i i')
    (fun _ _ d e f => t.old_hh u j z d e f i i')
    (fun _ _ d e f => (u.absent d e f).2.2)
  rw [localSum,← FixedTwist.reverse u.sp.pr (fun i => by have := u.sp.large i; omega) u.coprime]
  exact k

end Survey
end
end CasselsRelations.Arith

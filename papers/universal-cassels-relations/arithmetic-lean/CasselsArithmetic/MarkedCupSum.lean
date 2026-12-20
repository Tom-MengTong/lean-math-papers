module

public import CasselsArithmetic.MarkedCupLaw
public import CasselsArithmetic.ResponseBlocks

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace MarkedCup
open Survey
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

variable (j : Absolute.Complete (Xcurve r D) τ)
  (k : ∀ i, Absolute.Complete (Xcurve (b i) D) τ)
local notation "f" => fun i => carry h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ

omit [Fintype J]
include j in
theorem sum (x y : S) : response u h hg w τ x y =
    ∑ i, Absolute.pairing (k i) (f i x) (f i y) := by
  have d (i) := subtract h (w i) hg u.adm u.ref (u.cert i) u.cv (u.cov i) τ j (k i) x y
  unfold response
  simp_rw [d]
  obtain ⟨m,e⟩ := u.ev
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,e,← two_mul,
    mul_comm,mul_smul,two_nsmul,twice,smul_zero,zero_sub]
  exact neg_eq_of_add_eq_zero_left (twice _)

include j k in
theorem diagonal (x : S) : response u h hg w τ x x = 0 := by
  rw [sum u h hg w τ j k]
  exact Finset.sum_eq_zero fun _ _ => Absolute.alternating _ rfl rfl _

end MarkedCup
end
end CasselsRelations.Arith

import NVQuot
import NTShape
import ActualRows
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField

/-! Actual Selmer groups over number fields, at all levels.
The Selmer condition is imposed at every finite and infinite place. -/
open TauCeti TauCeti.ContCohomology TauCeti.GlobalNumberFields FourSelmer.Pure
noncomputable section
namespace FourSelmer.Tower

variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)

abbrev S (m : ℕ) := W.sha.comap (Tier.forget W m)

lemma at_places (m : ℕ)
    (τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion) :
    S W m = W.selmerGroup τ m := by
  ext c
  rw [S,W.sha_eq_shafarevichTateGroup τ,AddSubgroup.mem_comap,W.mem_selmerGroup_iff]

lemma exponent (m : ℕ) (x : S W m) : m • x = 0 := by
  apply Subtype.ext
  exact nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val

theorem finite [W.IsElliptic] (m : ℕ) [NeZero m] : Finite (S W m) := by
  let τ : ∀ v : Place K, SeparableClosure K →ₐ[K] SeparableClosure v.Completion :=
    fun _ => IsSepClosed.lift
  rw [at_places W m τ]
  exact W.finite_selmerGroup_place m τ

lemma unit (K : Type) [Field K] [CharZero K] (m : ℕ) [NeZero m] :
    IsUnit (m:K) := (Nat.cast_ne_zero.2 (NeZero.ne m)).isUnit

variable [DecidableEq K] [W.IsElliptic]

def kummer (m : ℕ) [NeZero m] : W.toAffine.Point →+ S W m :=
  (W.kummerMap m (unit K m)).codRestrict _ (by
    intro x
    have h : W.kummerMap m (unit K m) x ∈ (W.kummerMap m (unit K m)).range := ⟨x,rfl⟩
    rw [W.range_kummerMap,AddMonoidHom.mem_ker] at h
    exact (show Tier.forget W m _ ∈ W.sha by rw [show Tier.forget W m
      (W.kummerMap m (unit K m) x) = 0 from h];exact W.sha.zero_mem))

abbrev quotient (n : ℕ) [NeZero n] := (S W n) ⧸ Pure.image (kummer W n)

def path (i : ℕ) := Pure.width (2^(i+1)) (quotient W (2^(i+1)))

theorem correct (i : ℕ) : Rank (2^(i+1)) (quotient W (2^(i+1))) (path W i) := by
  have : Finite (S W (2^(i+1))) := finite W _
  exact max_rank (Nat.one_lt_two_pow (by omega))

def asRow : Sample.Row where
  S₂ := S W 2
  S₄ := S W 4
  Sha := W.sha
  exponent := exponent W 4
  rank := Module.finrank ℤ W.toAffine.Point

theorem match_two (h : GroupType.elementary W.toAffine.Point)
    (v : Nat.card {t : W.toAffine.Point | (2:ℕ) • t = 0} = 4) :
    Encodes (asRow W) (path W 0) (path W 1) := by
  have : Finite (S W 2) := finite W 2
  let D := Tier.rows W (unit K 2) (unit K 4) W.sha
  have z := from_ranks D h (exponent W 2) v (r:=path W 0) (j:=path W 1)
    (correct W 0) (correct W 1)
  exact ⟨z.small,z.card,z.type⟩

#print axioms at_places
#print axioms finite
#print axioms correct
#print axioms match_two
end FourSelmer.Tower

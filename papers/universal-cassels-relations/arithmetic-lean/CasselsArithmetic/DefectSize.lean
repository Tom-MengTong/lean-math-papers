module

public import CasselsArithmetic.ProjectionRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup

theorem four_term_card {A B C Q : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup Q] (i : A →+ B) (j : B →+ C) (p : C →+ Q)
    (inj : Function.Injective i) (e : Function.Exact i j.rangeRestrict)
    (k : Function.Exact j p) (s : Function.Surjective p) :
    Nat.card B * Nat.card Q = Nat.card A * Nat.card C := by
  have le := AddSubgroup.card_ker_mul_card_of_surjective j.rangeRestrict_surjective
  have ri := AddSubgroup.card_ker_mul_card_of_surjective s
  rw [e.addMonoidHom_ker_eq,← Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv] at le
  rw [k.addMonoidHom_ker_eq] at ri
  rw [← le,mul_assoc,ri]

theorem quotient_card {A : Type} [AddCommGroup A] {M N : AddSubgroup A} (e : M = N) :
    Nat.card (A ⧸ M) = Nat.card (A ⧸ N) :=
  Nat.card_congr (quotientAddEquivOfEq e).toEquiv

variable {a b a' b' : ℚ} [(model a b).IsElliptic] [(model a' b').IsElliptic]
  (ψ : Isogeny (model a b).toAffine (model a' b').toAffine) (τ : Places)
  (d : ψ.degree = 2) (t : OnlyTwo (W := model a b) (torsionT a b))
  (u : OnlyTwo (W := model a' b') (torsionT a' b'))

set_option maxHeartbeats 700000 in
theorem sha_size :
    Nat.card (Ordinary (W := model a b) τ (T := torsionT a b) t ψ.degree d) *
      Nat.card (ShaDefect ψ τ d) =
    Nat.card (Reduced ψ τ u) * Nat.card (Reduced ψ.dual τ t) := by
  let i := ψ.selmerGroupToTorsion (L := Loc) τ
  let j := ψ.selmerGroupTorsionToDual (L := Loc) τ
  let z := middle ψ (L := Loc) τ d (torsionT a b)
  have zz := middle_twice ψ (L := Loc) τ d t
  obtain ⟨_,ker,im,_,inj,e,_⟩ := marked_sequence ψ (L := Loc) τ d t u
  have m : pairSub (j z) (image_twice j z zz) =
      pairSub (connecting ψ.dual (L := Loc) τ (torsionT a b))
        (connecting_twice ψ.dual (L := Loc) τ t) := by
    ext x
    change x = 0 ∨ x = j z ↔ x = 0 ∨ x = connecting ψ.dual (L := Loc) τ (torsionT a b)
    rw [show j z = _ from im]
  exact (four_term_card (pureInclusion i z zz) (reducedJ ψ τ d t) (pureObstruction ψ τ d t)
    inj e (pure_obstruction_exact ψ τ d t) (pure_obstruction_onto ψ τ d t)).trans
      (congrArg₂ (· * ·) (quotient_card ker) (quotient_card m))

theorem card_ordinary_two {W : WeierstrassCurve ℚ} [W.IsElliptic] {T : W.toAffine.Point}
    (τ : Places) (t : OnlyTwo (W := W) T) {m : ℕ} (e : m = 2) :
    Nat.card (Ordinary τ t m e) = Nat.card (Ordinary τ t 2 rfl) := by subst m;rfl

theorem card_vec (n : ℕ) : Nat.card (Vec n) = 2^n := by
  rw [Vec,Nat.card_fun,Nat.card_fin,F,Nat.card_zmod]

end
end CasselsRelations.Arith

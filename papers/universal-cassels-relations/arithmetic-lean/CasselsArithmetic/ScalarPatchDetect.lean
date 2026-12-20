module

public import CasselsArithmetic.ThinSlots
public import CasselsArithmetic.ErrorCharacters

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ScalarPatch
open Primes CasselsRelations.Frame QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
  (ψ : Isogeny W.toAffine V.toAffine) (τ : Places) (d : ψ.degree = 2)
local notation "B" => ψ.dual.selmerGroup (L := Loc) τ
local notation "A" => ψ.selmerGroup (L := Loc) τ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

theorem local_squares (z : ℤ) (sf : Squarefree z.natAbs)
    (sq : ∀ p : ℕ, ∀ [Fact p.Prime], IsSquare (z:ℚ_[p])) : z = 1 := by
  have v : z.natAbs = 1 := by
    by_contra m
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd m
    let _ : Fact p.Prime := ⟨hp⟩
    exact no_square_norm ((int_norm_eq z).symm.trans (norm_twist sf dv)) (sq p)
  rcases show z = 1 ∨ z = -1 by omega with e|e
  · exact e
  subst z
  have k := mod_four_of_square (sq 2)
  norm_num at k
  exact absurd k (by decide)

include d in
theorem detected (x : rawKernel ψ)
    (hx : ∀ p : Nat.Primes, ψ.kerRes (τ (fp p)) x = 0) : x = 0 := by
  obtain ⟨η,i⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨u,z,zu,sf,a⟩ := class_normal (explicitCoeff1 _ _ η continuous_of_discreteTopology x)
  have e : z = 1 := by
    apply local_squares _ sf
    intro p hp
    obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ_[p])
      ((ψ.baseChange ℚ_[p]).natCard_kerCoeff_eq_degree.trans ((local_degree ψ _).trans d))
      (natCard_kummerCoeff (two_unit ℚ_[p]))
    have t := two_restrict (K := ℚ_[p]) (τ (finitePlace p)) ψ i j x u a
    have b : ψ.kerRes (τ (finitePlace p)) x = 0 := hx ⟨p,hp.out⟩
    erw [b,map_zero] at t
    have v := (value_zero_iff _).mp t.symm
    change IsSquare (algebraMap ℚ ℚ_[p] u.val) at v
    rwa [zu,map_intCast] at v
  have r : u = 1 := Units.ext (by rw [zu,e,Int.cast_one,Units.val_one])
  apply (explicitCoeff1_bijective _ _ i).injective
  rw [a,r,map_zero]
  simp [value]

include d in
theorem test_places [Finite A] :
    ∃ S : Finset Nat.Primes, ∀ y : A, (∀ p ∈ S, ψ.kerRes (τ (fp p)) y.val = 0) → y = 0 := by
  have w (y : A) : ∃ p : Nat.Primes, ψ.kerRes (τ (fp p)) y.val = 0 → y = 0 := by
    by_contra! a
    exact (a ⟨2,by decide⟩).2 (Subtype.ext (detected ψ τ d _ (fun p => (a p).1)))
  choose p hp using w
  let _ := Fintype.ofFinite A
  exact ⟨Finset.univ.image p,fun y q => hp y (q _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))⟩

end ScalarPatch
end
end CasselsRelations.Arith

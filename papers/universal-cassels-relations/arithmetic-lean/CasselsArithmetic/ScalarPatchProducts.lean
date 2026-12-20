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

def num (U : Finset Nat.Primes) := ∏ p ∈ U, p.val

theorem positive (U : Finset Nat.Primes) : 0 < num U :=
  Finset.prod_pos fun p _ => p.property.pos

theorem away {U : Finset Nat.Primes} (p : Nat.Primes)
    [Fact p.val.Prime] (a : p ∉ U) : ‖(num U : ℚ_[p.val])‖ = 1 := by
  simp only [num,Nat.cast_prod,norm_prod]
  apply Finset.prod_eq_one
  intro q hq
  exact nat_norm ((Nat.coprime_primes p.property q.property).mpr
    (fun e => a ((Subtype.ext e : p = q).symm ▸ hq)))

theorem at_prime {U : Finset Nat.Primes} (p : Nat.Primes)
    [Fact p.val.Prime] (a : p ∈ U) :
    ‖(num U : ℚ_[p.val])‖ = ‖(p.val:ℚ_[p.val])‖ := by
  have w : p.val * num (U.erase p) = num U :=
    Finset.mul_prod_erase U (fun p : Nat.Primes => p.val) a
  rw [← w,Nat.cast_mul,norm_mul,away p (Finset.notMem_erase _ _),mul_one]

theorem separate_sets (U V : Finset Nat.Primes) (e : IsSquare ((num U : ℚ)*num V)) :
    U = V := by
  have subset (M N : Finset Nat.Primes) (h : IsSquare ((num M : ℚ)*num N)) : M ⊆ N := by
    intro p hp
    let _ : Fact p.val.Prime := ⟨p.property⟩
    by_contra z
    have q := h.map (algebraMap ℚ ℚ_[p.val])
    rw [map_mul,map_natCast,map_natCast] at q
    exact no_square_norm (by rw [norm_mul,at_prime p hp,away p z,mul_one]) q
  exact Finset.Subset.antisymm (subset U V e) (subset V U (by rwa [mul_comm]))

variable {a b : ℚ} [(model a b).IsElliptic]
  (φ : Isogeny W.toAffine (model a b).toAffine)
  {η : (ofIsogeny φ).KerCoeff →+[AbsoluteGaloisGroup ℚ] KummerCoeff ℚ 2}

theorem distinct (g : Finset Nat.Primes → rawKernel φ)
    (u : ∀ U, IntRow φ η (num U) (g U)) : Function.Injective g := by
  intro U V h
  obtain ⟨x,hx,a⟩ := u U
  obtain ⟨y,hy,b⟩ := u V
  have e : value x = value y := by rw [← a,← b,h]
  apply separate_sets
  have q := (value_eq_square _ _).mp e
  rwa [hx,hy,Int.cast_natCast,Int.cast_natCast] at q

end ScalarPatch
end
end CasselsRelations.Arith

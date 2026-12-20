module

public import CasselsArithmetic.ResiduePairVanish

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace ResiduePair
open Primes CasselsRelations.Frame ValuativeRel
variable {p : ℕ} [ppr : Fact p.Prime]
local notation "R" => ℚ_[p]
local notation "G" => AbsoluteGaloisGroup R
local notation "U" => KummerCoeff R 2
local notation "C" => Z1 G U

variable {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic]
local notation "M" => X.TorsionCoeff 2
local notation "Z" => Z1 G M
local notation "P" => X.torsionWeilBrauerPairing 2 (two_unit R)
local notation "L" => X.localTateWeilPairing 2 (two_unit R)

open Mixed
variable {s t : AbsoluteGaloisGroup ℚ_[p]}
local notation "W" => X.torsionCoeffWeilPairing 2 (two_unit R)

theorem detects (a : Split X) (x : Z) (n : x.val t ≠ 0) :
    ∃ y : Z, L (H1pi _ _ x) (H1pi _ _ y) ≠ 0 := by
  by_contra! h
  have r : L (H1pi _ _ x) = 0 := by
    ext z
    exact h z
  have j := (X.localTateWeilPairing_bijective 2 (two_unit R)).injective
    (r.trans (map_zero _).symm)
  change (x : H1 G M) = 0 at j
  rw [H1pi_eq_zero_iff,mem_B1_iff] at j
  obtain ⟨m,e⟩ := j
  exact n ((e t).symm.trans (sub_eq_zero.mpr (a t m)))

theorem read (a : Split X) (o : Isotropic X)
    (k : Tame (p := p) s) (l : Generator (p := p) t)
    (x y : Z) (e : ∀ σ ∈ inert R, x.val σ = 0) :
    L (H1pi _ _ x) (H1pi _ _ y) = bit X (x.val t) (y.val s) := by
  have zero (z : Z) (n : bit X (x.val t) (z.val s) = 0) :
      L (H1pi _ _ x) (H1pi _ _ z) = 0 := by
    apply ZMod.toRatAddCircle_injective 2
    rw [X.toRatAddCircle_localTateWeilPairing,vanish a o k l x z e n,map_zero,map_zero]
  rcases binary (bit X (x.val t) (y.val s)) with j|j
  · exact (zero y j).trans j.symm
  have n : x.val t ≠ 0 := by intro u; simp [u] at j
  obtain ⟨z,h⟩ := detects a x n
  have b := (binary _).resolve_left (mt (zero z) h)
  have f := zero (y-z) (by
    change bit X (x.val t) (y.val s - z.val s) = 0
    rw [map_sub,b,j,sub_self])
  change L (H1pi _ _ x) (H1pi _ _ y - H1pi _ _ z) = 0 at f
  rw [map_sub] at f
  exact (sub_eq_zero.mp f).trans (((binary _).resolve_left h).trans j.symm)

theorem invariant (a : Split X) (o : Isotropic X)
    (k : Tame (p := p) s) (l : Generator (p := p) t)
    (x y : Z) (e : ∀ σ ∈ inert R, x.val σ = 0) :
    invMap R (P (H1pi _ _ x) (H1pi _ _ y)) =
      ZMod.toRatAddCircle 2 (bit X (x.val t) (y.val s)) := by
  rw [← X.toRatAddCircle_localTateWeilPairing,read a o k l x y e]

end ResiduePair
end
end CasselsRelations.Arith

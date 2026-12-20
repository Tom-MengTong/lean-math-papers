module

public import CasselsArithmetic.TwelveRead
public import CasselsArithmetic.InertImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)
local notation "Z" => ℤ_[2]
local notation "R" => ℚ_[2]

theorem four_classes {x : R} (e : EvenVal x) :
    IsSquare x ∨ IsSquare (x*5) ∨ IsSquare (x*3) ∨ IsSquare (x*15) := by
  by_cases a : x = 0
  · exact Or.inl (a.symm ▸ IsSquare.zero)
  obtain ⟨u,t,i,l⟩ := e.normal a
  let f := PadicInt.toZModPow (p:=2) 3
  have a (n : ℤ) (eq : f u*n = 1) : IsSquare (x*n) := by
    have j : f (u*n) = 1 := by rw [map_mul,map_intCast];exact eq
    have g := (dyadic_residue j).mul (show IsSquare (t^2) from ⟨t,pow_two _⟩)
    rw [l]
    convert g using 1
    push_cast
    ring
  have test : ∀ v : ZMod 8, IsUnit v → v*1 = 1 ∨ v*5 = 1 ∨ v*3 = 1 ∨ v*15 = 1 := by decide
  rcases test _ (i.map f) with h | h | h | h
  · left;simpa using a 1 (by simpa using h)
  · right;left;simpa using a 5 (by simpa using h)
  · right;right;left;simpa using a 3 (by simpa using h)
  · right;right;right;simpa using a 15 (by simpa using h)

variable {r : Row} {D d : ℕ}
theorem dyadic_line (g : Good r D) (c : Certified r d) (e : D ≡ 13 [MOD 40]) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
    scalarLine (coeffA r D) (coeffB r D) R := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  intro x a
  have bad (z : ℤ) (n : (z:R) ≠ 0) (l : (z:ZMod 4) = -1) (s : IsSquare (x*z)) : False :=
    minus_mod_four l ((source_two c e n (.inr l)).mp (a.square_mul_iff n s))
  rcases four_classes ((two_parity g c e x).1 a) with j|j|j|j
  · exact .inl j
  · exact .inr j
  · exact (bad 3 (by norm_num) (by decide) (by simpa using j)).elim
  · exact (bad 15 (by norm_num) (by decide) (by simpa using j)).elim

end
end CasselsRelations.Arith

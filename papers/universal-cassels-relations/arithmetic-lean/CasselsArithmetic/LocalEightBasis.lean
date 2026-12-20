module

public import CasselsArithmetic.LocalEightUnramified

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
open Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8


local notation "P" => globalLabel h hg
local notation "T₀" => T r D
local notation "X" => Xcurve r D
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)

theorem coords (z : U) (L : U →+ F) :
    L z = L T₀ * x₁ z + L P * x₂ z := by
  have o := test_ne (Pnz h hg) (Tnz r D) (axes h hg).symm
  have p := test_ne (Tnz r D) (Pnz h hg) (axes h hg)
  have a := (test_ker (Pnz h hg) _).mpr (Or.inr rfl)
  have b := (test_ker (Tnz r D) _).mpr (Or.inr rfl)
  rcases span_axes h hg z with rfl|rfl|rfl|rfl <;> simp [o,p,a,b]

theorem separate {z : U} (a : x₁ z = 0) (b : x₂ z = 0) : z = 0 := by
  rcases (test_ker _ _).mp b with e|e
  · exact e
  exact False.elim (one_ne_zero ((test_ne (Pnz h hg) (Tnz _ _) (axes h hg).symm).symm.trans
    ((congrArg x₁ e.symm).trans a)))

theorem read_bit (z w : U) :
    ResiduePair.bit (Xcurve r D) z w = x₁ z * x₂ w + x₂ z * x₁ w := by
  rw [ResiduePair.symmetric,coords h hg z (ResiduePair.bit (Xcurve r D) w),
    ResiduePair.symmetric w,ResiduePair.symmetric w,ResiduePair.bit_test (Tnz r D),
    ResiduePair.bit_test (Pnz h hg)]
  ring

theorem matrix (L : U →+ U) (v z : U) :
    ResiduePair.bit (Xcurve r D) (L v) z =
      Blocks42.moving (x₁ (L T₀)) (x₁ (L P)) (x₂ (L T₀)) (x₂ (L P))
        (x₁ v) (x₂ v) (x₁ z) (x₂ z) := by
  have a := coords h hg v ((x₁).comp L)
  have b := coords h hg v ((x₂).comp L)
  rw [read_bit h hg,Blocks42.moving]
  simp only [AddMonoidHom.comp_apply] at a b
  rw [a,b]

theorem transport {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
    (z w : U) :
    ResiduePair.bit ((Xcurve r D)⁄K)
        ((Xcurve r D).torsionCoeffBaseChange τ 2 z)
        ((Xcurve r D).torsionCoeffBaseChange τ 2 w) = ResiduePair.bit (Xcurve r D) z w := by
  by_cases a : z = 0
  · simp [a]
  have i : Function.Injective ((Xcurve r D).torsionCoeffBaseChange τ 2) :=
    (atTwo τ (Xcurve r D)).injective
  have b := mt (map_eq_zero_iff _ i).mp a
  rw [ResiduePair.bit_test a,ResiduePair.bit_test b,test_eval,test_eval]
  exact chip_inj _ i _ _

end LocalEight
end
end CasselsRelations.Arith

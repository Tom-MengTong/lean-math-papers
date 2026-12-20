module

public import CasselsArithmetic.LocalEightRead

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

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

variable {p : ℕ} [pp : Fact p.Prime]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s t : AbsoluteGaloisGroup ℚ_[p]} (odd : 2 < p) (n : ¬p ∣ 5)
    (k : ResiduePair.Tame (p := p) s) (l : ResiduePair.Generator (p := p) t)
    (m : Squarefree D) (u : p ∣ D)
local notation "K" => ℚ_[p]
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)
local notation "ref₄" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

local notation "σ₀" => absoluteGaloisGroupMap τ s
local notation "σ₁" => absoluteGaloisGroupMap τ t
local notation "T₀" => T r D
local notation "P" => globalLabel h hg
local notation "x₁" => test (Pnz h hg)
local notation "x₂" => test (Tnz r D)
local notation "into" => ZMod.toRatAddCircle 2

variable {J : Type} [Fintype J] {o : Old J}
    (c : ∀ i, Certified (b i) o.d) (v : ∀ i, covered o (b i))
    (fresh : ∀ j, p.Coprime (o.p j)) (sq' : IsSquare (5:ℚ_[p]))

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1000000
include ev odd n k m u c v fresh sq'


include l in
theorem moving_first {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z z' : U} (zs : x.val s = π z) (vs : y.val s = π z') (a₀ : x₂ z = 0) :
    invMap K (∑ i, C i) =
      into (x₁ (B σ₁ T₀) * x₁ z * x₂ z' + left o b p * x₁ z * x₁ z') := by
  have i : B σ₀ z = 0 := by
    rcases (test_ker _ _).mp a₀ with rfl|rfl
    · exact map_zero _
    exact first h hg w M L ev τ odd k sq' (fun i => (coprime c v fresh i).1)
  rw [split_value h hg w M L τ odd n k l m u sq' known hx zs vs i,matrix h hg,
    Blocks42.moving,a₀,mul_zero,mul_zero,add_zero,add_zero,
    left_read h hg w M L ev τ odd l c v fresh sq']

include M L l in
theorem moving_kk {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z z' : U} (zs : x.val s = π z) (vs : y.val s = π z') (a₀ : x₂ z = 0) (a₁ : x₂ z' = 0) :
    invMap K (∑ i, C i) = into (left o b p * (x₁ z * x₁ z')) := by
  rw [moving_first h hg w M L ev τ odd n k l m u c v fresh sq' known hx zs vs a₀,
    a₁,mul_zero,zero_add,mul_assoc]

include M L l j in
theorem moving_kh {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z z' : U} (zs : x.val s = π z) (vs : y.val s = π z') (a₀ : x₂ z = 0) :
    invMap K (∑ i, C i) = into (linear o (Trace.H o b) p * (x₁ z * x₂ z')) := by
  have d := (left_read h hg w M L ev τ odd l c v fresh sq').symm.trans
    (lower_zero h hg w M L ev j σ₁)
  rw [moving_first h hg w M L ev τ odd n k l m u c v fresh sq' known hx zs vs a₀,d,
    zero_mul,zero_mul,add_zero,middle_read h hg w M L ev j τ odd l c v fresh sq',mul_assoc]

include M L l j in
theorem moving_hh (q : Trace.H o b = 0)
    {x y : Z} {C : I → Br K} (known : Known h hg w τ x y C)
    (hx : H1pi _ _ x ∈ ((X).kummerMap 2 (two_unit K)).range)
    {z z' : U} (zs : x.val s = π z) (vs : y.val s = π z') :
    invMap K (∑ i, C i) = into (right o b p * (x₂ z * x₂ z')) := by
  have i := all h hg w M L ev j τ odd k sq' (fun i => (coprime c v fresh i).1)
    (fun i => (coprime c v fresh i).2) z
  have d : x₁ (B σ₁ T₀) = 0 := by
    rw [middle_read h hg w M L ev j τ odd l c v fresh sq',q]
    simp [linear]
  have r₁ := right_read h hg w M L ev j τ odd l c v fresh sq'
  rw [d,add_zero] at r₁
  rw [split_value h hg w M L τ odd n k l m u sq' known hx zs vs i,matrix h hg,
    Blocks42.moving,← Mixed.diagonal h hg w M L ev j σ₁,d,
    lower_zero h hg w M L ev j,r₁]
  simp [mul_assoc]

end LocalEight
end
end CasselsRelations.Arith

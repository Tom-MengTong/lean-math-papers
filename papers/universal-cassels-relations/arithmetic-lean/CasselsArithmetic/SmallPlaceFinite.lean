module

public import CasselsArithmetic.SmallPlaceReal
public import CasselsArithmetic.DyadicImage

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SmallPlace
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

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)

open LocalEight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

variable {d : ℕ} (cr : Certified r d) (m : D ≡ 13 [MOD 40])

include h cr m in
theorem five_zero {z : XH r D ℚ_[5]} (hx : z ∈ (ordMap (Xcurve r D) ℚ_[5]).range)
    (e : fstRead r D ℚ_[5] z = 0) : z = 0 := by
  rcases (five_image h cr m z).mp hx with t|t
  · exact t
  obtain ⟨u,l,k⟩ := Twist.first_mark (K := ℚ_[5]) (r := r) (D := D)
  change z = Twist.mark r D ℚ_[5] at t
  have a : IsSquare (5:ℚ_[5]) := l ▸ (value_zero_iff u).mp
    (k.symm.trans ((congrArg (fstRead r D _) t.symm).trans e))
  obtain ⟨v,b⟩ := a
  have q : (5:ℚ_[5]).valuation = 1 := by simp
  rw [← pow_two] at b
  rw [b,Padic.valuation_pow] at q
  omega

include h cr m in
theorem at_two_inj {x y : XH r D ℚ_[2]} (hx : x ∈ (ordMap (Xcurve r D) ℚ_[2]).range)
    (hy : y ∈ (ordMap (Xcurve r D) ℚ_[2]).range)
    (e : fstRead r D ℚ_[2] x = fstRead r D ℚ_[2] y) : x = y := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  obtain ⟨φ,dφ,_⟩ := h.quotient
  obtain ⟨P₀,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  exact same_lift (a := coeffA r D) (b := coeffB r D)
    (a' := -2*coeffA r D) (b' := coeffT r D) φ dφ h.only_two.1 h.only_two.2 (dyadic_line h cr m)
    (k := (r.W:ℚ_[2])^2*D) (by unfold coeffB;push_cast;ring) P₀ Q e

include h cr m in
theorem two_zero {x : XH r D ℚ_[2]} (hx : x ∈ (ordMap (Xcurve r D) ℚ_[2]).range)
    (e : fstRead r D ℚ_[2] x = 0) : x = 0 :=
  at_two_inj h cr m hx (AddSubgroup.zero_mem _) (e.trans (map_zero _).symm)

include h cr m in
theorem two_mark {x : XH r D ℚ_[2]} (hx : x ∈ (ordMap (Xcurve r D) ℚ_[2]).range)
    {u : ℚ_[2]ˣ} (e : fstRead r D ℚ_[2] x = value u)
    (a : IsSquare (u:ℚ_[2]) ∨ IsSquare ((u:ℚ_[2])*5)) :
    x = 0 ∨ x = Twist.mark r D ℚ_[2] := by
  rcases a with b|b
  · exact Or.inl (two_zero h cr m hx (e.trans ((value_zero_iff _).mpr b)))
  obtain ⟨v,l,k⟩ := Twist.first_mark (K := ℚ_[2]) (r := r) (D := D)
  refine Or.inr (at_two_inj h cr m hx ⟨_,rfl⟩ (e.trans (Eq.trans ?_ k.symm)))
  rw [value_eq_square,l]
  exact b

end SmallPlace
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.LocalEightQuiet
public import CasselsArithmetic.LocalEightSplit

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

variable (sq' : IsSquare (5:ℚ_[p])) (np : ∀ i, ¬p ∣ (b i).N.natAbs)
    (wp : ∀ i, ¬p ∣ (b i).W.natAbs)

theorem silent_product {z : I → Closure} (v : ∀ i, z i ≠ 0) {σ : G}
    (f₀ : ∀ i, Mixed.Reads σ (z i) 0) {d : F}
    (a₀ : Mixed.Reads σ (∏ i, z i) d) : d = 0 := by
  have a₁ := Mixed.Reads.prod (f := z) (c := fun _ => 0) (S := Finset.univ)
    (σ := σ) (fun i _ => f₀ i)
  rw [Finset.sum_const_zero] at a₁
  exact a₀.unique a₁ (Finset.prod_ne_zero_iff.mpr fun i _ => v i)

include ev odd k sq' np
theorem first : B σ₀ T₀ = 0 := by
  obtain ⟨a,b'⟩ := on_split h hg w M L ev (fixed hg τ sq' s)
  apply separate h hg
  · exact silent_product (fun i => Zne (w i) hg)
      (fun i => row_silent hg τ odd k (np i) sq') b'
  exact silent_product (z := fun i => ((b i).N:Closure)) (fun i => by
    exact_mod_cast Int.natAbs_ne_zero.mp (w i).n) (fun i => int_read τ odd k (np i)) a

include j wp in
theorem all (v : U) : B σ₀ v = 0 := by
  have z := first h hg w M L ev τ odd k sq' np
  have z₁ : x₁ (B σ₀ T₀) = 0 := by rw [z,map_zero]
  have y : B σ₀ P = 0 := by
    apply separate h hg
    · exact silent_product (z := fun i => ((b i).W:Closure)) (fun i => by
        exact_mod_cast Int.natAbs_ne_zero.mp (w i).w)
        (fun i => int_read τ odd k (wp i))
        (UpperEntry.upper h hg w M L ev j (fixed hg τ sq' s) z₁)
    exact (Mixed.diagonal h hg w M L ev j σ₀).symm.trans z₁
  rcases span_axes h hg v with rfl|rfl|rfl|rfl <;> simp only [map_zero,map_add,z,y,zero_add]

end LocalEight
end
end CasselsRelations.Arith

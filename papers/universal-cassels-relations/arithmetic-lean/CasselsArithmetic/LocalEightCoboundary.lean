module

public import CasselsArithmetic.LocalEightBasis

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

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D


include ev j
theorem vanishing (q : Trace.InField b 1) (σ : G) (e : σ g = g) :
    B σ T₀ = 0 := by
  obtain ⟨x,y,d⟩ := q
  have a₀ := d g hg
  rw [Int.cast_one,mul_one] at a₀
  have p : Mixed.Reads σ (∏ i, Z (b i) g) 0 := by
    change Mixed.Reads σ (∏ i, Trace.rowVal (b i) g) 0
    rw [a₀]
    exact Mixed.Reads.square (by simp [e])
  exact separate h hg ((on_split h hg w M L ev e).2.unique p
    (Finset.prod_ne_zero_iff.mpr fun i _ => Zne (w i) hg)) (lower_zero h hg w M L ev j σ)

theorem coboundary (q : Trace.InField b 1) :
    ∃ x : U, ∀ σ : G, σ • x - x = B σ T₀ := by
  by_cases t : ∀ σ : G, B σ T₀ = 0
  · exact ⟨0,fun σ => by rw [t,smul_zero,sub_self]⟩
  push Not at t
  obtain ⟨τ,r⟩ := t
  have a₀ : B τ T₀ = T₀ := ((test_ker _ _).mp (lower_zero h hg w M L ev j τ)).resolve_left r
  have p := vanishing h hg w M L ev j q
  have a₁ := (sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg τ).trans hg.symm)).resolve_left
    (mt (p τ) r)
  refine ⟨P,fun σ => ?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm) with e|e
  · rw [p _ e,fixed_actions h hg σ e,sub_self]
  have a₂ := p (σ*τ) (by simp [AlgEquiv.mul_apply,a₁,e])
  rw [multiply,a₀,actionT,actionT] at a₂
  rw [swap h hg σ e,add_sub_cancel_right]
  exact add_left_cancel ((two_zero T₀).trans a₂.symm)

end LocalEight
end
end CasselsRelations.Arith

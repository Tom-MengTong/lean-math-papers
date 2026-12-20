module

public import CasselsArithmetic.LocalEightMoving
public import CasselsArithmetic.LocalEightCoboundary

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

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)
local notation "ref₄" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

local notation "T₀" => T r D
local notation "P" => globalLabel h hg

include h hg τ in
theorem invariant_line (ns : ¬IsSquare (5:K)) {z : U}
    (e : ∀ g' : H, g' • π z = π z) : z = 0 ∨ z = T₀ := by
  obtain ⟨ρ,l⟩ := Twist.flip_exists (u := τ g) (by rw [← map_pow,hg,map_ofNat]) ns
  let σ := absoluteGaloisGroupMap τ ρ
  have ne : σ g ≠ g := fun t => l ((absoluteGaloisGroupMap_commutes τ ρ g).symm.trans
    (congrArg τ t))
  have eq := (sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm)).resolve_left ne
  have a : σ • z = z := (atTwo τ (Xcurve r D)).injective
    (((Xcurve r D).torsionCoeffBaseChange_smul τ 2 ρ z).trans (e ρ))
  apply (test_ker _ _).mp
  rw [← first_test h hg z σ eq,a,two_zero,map_zero]

include ev j in
theorem zero_class (q : Trace.InField b 1) {z : U} (e : z = 0 ∨ z = T₀)
    (d : Z) (rd : ∀ σ : H, d.val σ = π (B (absoluteGaloisGroupMap τ σ) z)) :
    H1pi _ _ d = 0 := by
  rw [QuotientAddGroup.mk'_apply,H1pi_eq_zero_iff,mem_B1_iff]
  rcases e with rfl|rfl
  · exact ⟨0,fun σ => by change σ • (0:(X).TorsionCoeff 2) - 0 = d.val σ; simp [rd]⟩
  obtain ⟨x,a₀⟩ := coboundary h hg w M L ev j q
  refine ⟨π x,fun σ => ?_⟩
  change σ • π x - π x = d.val σ
  rw [rd,← a₀,map_sub]
  exact congrArg (fun y => y - π x) ((A).torsionCoeffBaseChange_smul τ 2 σ x).symm

end LocalEight
end
end CasselsRelations.Arith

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
local notation "f" => localize τ (rows h h hg)
local notation "B" => sumGap h hg w M L

local notation "σ₀" => absoluteGaloisGroupMap τ s
local notation "σ₁" => absoluteGaloisGroupMap τ t

include hg in
theorem integral_label (sq' : IsSquare (5:K)) :
    ∃ z : ℤ_[p], z^2 = 5 ∧ τ g = algebraMap K _ (z:K) := by
  obtain ⟨y,t⟩ := sq'
  have a : y^2 = 5 := (sq y).trans t.symm
  have l : ‖y‖ ≤ 1 := by
    have b : ‖y‖^2 ≤ 1 := by rw [← norm_pow,a];simpa using (Padic.norm_int_le_one (p := p) 5)
    nlinarith
  let z : ℤ_[p] := ⟨y,l⟩
  have q : (τ g)^2 = (algebraMap K (SeparableClosure K) y)^2 := by
    rw [← map_pow,hg,← map_pow,a,map_ofNat,map_ofNat]
  have i : z^2 = 5 := by
    apply Subtype.ext
    rw [PadicInt.coe_pow]
    exact a.trans (by simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := p) 5).symm)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp q with e|e
  · exact ⟨z,i,e⟩
  exact ⟨-z,by rw [neg_sq,i],by rw [PadicInt.coe_neg,map_neg];exact e⟩

include odd k in
theorem unit_read {a : Closure} {y : K} (e : τ a = algebraMap K _ y) (b' : ‖y‖ = 1) :
    Mixed.Reads σ₀ a 0 := by
  obtain ⟨z,v⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  refine ⟨z,v,τ.injective ?_⟩
  erw [absoluteGaloisGroupMap_commutes τ s z,Mixed.sign_zero,one_mul]
  exact ResiduePair.root_silent odd (norm_pos_iff.mp (by rw [b'];exact zero_lt_one))
    ((map_pow τ z 2).symm.trans ((congrArg τ v).trans e))
    (by rw [Trace.unit_val b'];exact dvd_zero _) s k.1

include odd k in
theorem int_read {x : ℤ} (a : ¬p ∣ x.natAbs) : Mixed.Reads σ₀ x 0 :=
  unit_read τ odd k (by rw [map_intCast,map_intCast]) (int_norm (pp.out.coprime_iff_not_dvd.mpr a))

include hg odd k in
theorem row_silent {a : Row} (b' : ¬ p ∣ a.N.natAbs) (sq' : IsSquare (5:K)) :
    Mixed.Reads σ₀ (Mixed.Z a g) 0 := by
  obtain ⟨z,i,d⟩ := integral_label hg τ sq'
  let x : ℤ_[p] := a.A + z*a.B
  have e : PadicInt.toZMod x ≠ 0 := by
    simpa [x] using (mt (Trace.vanish_N (r := a) i) b')
  have b'' : ‖(x:K)‖ = 1 := by
    rw [← PadicInt.norm_def]
    exact le_antisymm (PadicInt.norm_le_one x) (not_lt.mp (mt (small_iff x).mp e))
  apply unit_read τ odd k _ b''
  simp [Mixed.Z,x,d]

end LocalEight
end
end CasselsRelations.Arith

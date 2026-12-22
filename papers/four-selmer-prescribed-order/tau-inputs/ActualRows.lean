import KummerCompat
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.Basic

open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Tier
variable {K : Type*} [Field K] (W : WeierstrassCurve K) {ι : Type*} {L : ι → Type*}
  [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
  (τ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (L i))
  {κ : Type*} {J : κ → Type*} [∀ i, Field (J i)] [∀ i, Algebra K (J i)]
  (σ : ∀ i, SeparableClosure K →ₐ[K] SeparableClosure (J i))

abbrev localSha := W.shafarevichTateGroup τ ⊓ W.shafarevichTateGroup σ
abbrev sel (m : ℕ) := W.selmerGroup τ m ⊓ W.selmerGroup σ m

theorem sel_eq (m : ℕ) : sel W τ σ m = (localSha W τ σ).comap (forget W m) := by
  ext x
  exact and_congr (W.mem_selmerGroup_iff τ m) (W.mem_selmerGroup_iff σ m)

variable [DecidableEq K] [W.IsElliptic]
    (h₂ : IsUnit ((2:ℕ) : K)) (h₄ : IsUnit ((4:ℕ) : K))

def actual : GroupType.Rows W.toAffine.Point (sel W τ σ 2) (sel W τ σ 4)
    (H1 (AbsoluteGaloisGroup K) W.PointCoeff) := by
  rw [sel_eq,sel_eq]
  exact rows W h₂ h₄ (localSha W τ σ)

omit [DecidableEq K] [W.IsElliptic] in
theorem exponent (x : sel W τ σ 2) : (2:ℕ) • x = 0 := by
  apply Subtype.ext
  exact nsmul_H1_eq_zero (fun t => AddSubgroup.torsionBy.nsmul t) x.val

theorem selmer_type {r j : ℕ}
    (ht : Nat.card ((actual W τ σ h₂ h₄).k '' {t | (2:ℕ) • t = 0}) = 4)
    (hr : Nat.card (sel W τ σ 2) = 2^(r+2))
    (hj : Nat.card (actual W τ σ h₂ h₄).p.range = 4 * 2^j) :
    Nonempty ((sel W τ σ 4) ≃+ GroupType.shape (r+2-j) j) :=
  (actual W τ σ h₂ h₄).shape_from_counts (exponent W τ σ) ht hr hj

#print axioms selmer_type
end FourSelmer.Tier

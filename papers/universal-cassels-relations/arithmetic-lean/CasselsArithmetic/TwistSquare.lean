module

public import CasselsArithmetic.TwistLabel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Twist

variable {K : Type} [Field K] [CharZero K] {u : SeparableClosure K}

theorem down {x : SeparableClosure K} {b : K} (e : x^2 = algebraMap K _ b)
    (a : ∀ σ : AbsoluteGaloisGroup K, σ x = x) : IsSquare b := by
  obtain ⟨y,hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr a
  refine ⟨y,(algebraMap K (SeparableClosure K)).injective ?_⟩
  rw [map_mul,hy,← sq,e]

theorem flip_exists (hu : u^2 = 5) (ns : ¬IsSquare (5:K)) :
    ∃ σ : AbsoluteGaloisGroup K, σ u ≠ u := by
  by_contra! h
  exact ns (down (hu.trans (map_ofNat _ 5).symm) h)

/-- Only the classes 1 and 5 become squares over K(√5). -/
theorem upstairs (hu : u^2 = 5) (ns : ¬IsSquare (5:K)) (m : ℕ) :
    IsSquare (m:SplitField u) ↔ IsSquare (m:K) ∨ IsSquare ((m:K)*5) := by
  constructor
  · rintro ⟨x,hx⟩
    let y : SeparableClosure K := x.val
    have e : y^2 = (m:SeparableClosure K) := by
      have w := congrArg (SplitField u).val hx
      rw [map_natCast,map_mul] at w
      exact (sq y).trans w.symm
    have eq (σ : AbsoluteGaloisGroup K) : σ y = y ∨ σ y = -y :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,e,map_natCast])
    have fix (σ : AbsoluteGaloisGroup K) (a : σ u = u) : σ y = y :=
      by have j := (stabilizer u σ).mpr a; rw [IntermediateField.mem_fixingSubgroup_iff] at j; exact j _ x.property
    have neg (σ : AbsoluteGaloisGroup K) (a : σ u ≠ u) : σ u = -u :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (show (σ u)^2 = u^2 by
        rw [← map_pow,hu,map_ofNat])).resolve_left a
    obtain ⟨τ,t⟩ := flip_exists hu ns
    have step (σ : AbsoluteGaloisGroup K) (a : σ u ≠ u) : σ (τ y) = y :=
      fix (σ*τ) (by change σ (τ u) = u; rw [neg τ t,map_neg,neg σ a,neg_neg])
    rcases eq τ with j|j
    · left
      apply down (e.trans (map_natCast _ m).symm)
      intro σ
      by_cases a : σ u = u
      · exact fix σ a
      simpa only [j] using step σ a
    right
    apply down (x := y*u) (by rw [mul_pow,e,hu,map_mul,map_natCast,map_ofNat])
    intro σ
    rw [map_mul]
    by_cases a : σ u = u
    · rw [a,fix σ a]
    have b := step σ a
    rw [j,map_neg] at b
    rw [neg σ a,mul_neg,← neg_mul,b]
  · have f : IsSquare (5:SplitField u) := by
      refine ⟨⟨u,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩,?_⟩
      apply Subtype.ext
      change ((SplitField u).val 5) = u*u
      rw [map_ofNat,← sq,hu]
    rintro (a|a)
    · simpa using a.map (algebraMap K (SplitField u))
    have b := (a.map (algebraMap K (SplitField u))).mul f
    rw [map_mul,map_natCast,map_ofNat,mul_assoc,← sq,mul_comm,cancel_square _ (by norm_num)] at b
    exact b

end Twist
end
end CasselsRelations.Arith

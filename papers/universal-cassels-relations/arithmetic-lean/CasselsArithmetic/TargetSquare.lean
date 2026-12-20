module

public import CasselsArithmetic.ReadBits

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f) (v : covered o r)


omit [Fintype J] in
theorem five_at_site {g : J → ℕ} (t : SplitData D f g)
    (i : J) [Fact (f i).Prime] : IsSquare (5 : ℚ_[f i]) := by
  obtain ⟨u,m,_⟩ := t.lift_root i
  refine ⟨u, ?_⟩
  rw [← sq, ← PadicInt.coe_pow,m]
  simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := f i) 5).symm

omit [(model (coeffA r D) (coeffB r D)).IsElliptic] in
include s v in
theorem target_square {g : J → ℕ} (t : SplitData D f g) (w : (J → F))
    (H : everywhere (-2*coeffA r D) (coeffT r D) (scalar f 0 0 w))
    (i : J) [Fact (f i).Prime] :
    IsSquare (scalar f 0 0 w : ℚ_[f i]) ↔ w i = 0 := by
  obtain ⟨u,m,_⟩ := t.lift_root i
  have e : (u : ℚ_[f i])^2 = 5 := by
    rw [← PadicInt.coe_pow,m]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := f i) 5
  obtain ⟨_,ha,_,hb⟩ := norm_coefficients (t.large i) t.sf (t.dv i) (s.away v i)
  have odd : 2 < f i := by have := t.large i;omega
  obtain ⟨z,ez,P,ep⟩ := H.2 (f i)
  have k := (selected odd (target_root r D _ e) ha hb (square_coefficients r D e).2
    z (w i) (ez.symm ▸ t.norm_rep w 0 i)).mp ⟨P,ep⟩
  constructor
  · intro sq
    by_contra ne
    exact no_square_norm (p := f i) ((t.norm_rep w 0 i).trans (ite_eq_right ne)) sq
  · intro bit
    rw [ite_eq_left bit] at k
    rw [← ez,← value_zero_iff]
    exact k

end
end CasselsRelations.Arith

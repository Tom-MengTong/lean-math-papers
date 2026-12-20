module

public import CasselsArithmetic.OuterCover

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

def sourceScalar (q : J → ℕ) (w : J → F) :=
  scalar q (dot (eps ∘ q) w) 0 w

theorem sourceScalar_ne {g : J → ℕ} (t : SplitData D f g) (w : (J → F)) :
    sourceScalar f w ≠ 0 := mul_ne_zero (by unfold sign;split <;> norm_num)
      (Int.natCast_ne_zero.mpr (t.magnitude w).ne')

omit [(Xcurve r D).IsElliptic] in
include h s v in
theorem split_hit {g : J → ℕ} (t : SplitData D f g) (w : (J → F))
    (i : J) [Fact (f i).Prime] :
    hit (coeffA r D) (coeffB r D) (sourceScalar f w : ℚ_[f i]) ↔
    (∑ j, readMatrix f g D j i * w j) = 0 := by
  obtain ⟨u,m,red⟩ := t.lift_root i
  have e : (u : ℚ_[f i])^2 = 5 := by
    rw [← PadicInt.coe_pow,m]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := f i) 5
  obtain ⟨ha,_,hb,_⟩ := norm_coefficients (t.large i) t.sf (t.dv i) (s.away v i)
  have odd : 2 < f i := by have := t.large i;omega
  have ne : (sourceScalar f w : ℚ_[f i]) ≠ 0 := by exact_mod_cast sourceScalar_ne t w
  rw [← t.source_local i w u red]
  have eq := (h.split_projection e).1
  unfold localTest
  refine Iff.trans ?_ (test_values _ ne (w i) _ (project (pointAt (source_root r D _ e)))
    (by simpa [sign] using eq))
  unfold hit
  refine exists_congr fun z => and_congr_right fun ez => ?_
  exact selected odd (source_root r D _ e) ha hb (square_coefficients r D e).1 z _
    (ez.symm ▸ t.norm_rep w _ i)

omit [(Xcurve r D).IsElliptic] in
include h c s v in
theorem off_split_hit (w : (J → F)) {p : ℕ} [Fact p.Prime] (out : ∀ i, p ≠ f i) :
    hit (coeffA r D) (coeffB r D) (sourceScalar f w : ℚ_[p]) := by
  obtain ⟨g,t⟩ := s.roots
  have n := sourceScalar_ne t w
  by_cases a : p = 5
  · subst p
    exact hit_square (by exact_mod_cast n) (t.at_five w _)
  by_cases u : p = 2
  · subst p
    have eq := (s.admissible.2.2.of_dvd o.dvd).trans o.class40
    exact (source_two c eq (by exact_mod_cast n : (sourceScalar f w : ℚ_[2]) ≠ 0)
      (by unfold sourceScalar;rw [t.four];exact sign_cases _)).mpr ((t.dyadic w _).mpr rfl)
  have odd : 2 < p := by have := (Fact.out : p.Prime).two_le;omega
  have y := (cover_hits h c s v odd a out (t.off_support w (dot (eps ∘ f) w) out)).1
  rw [PadicInt.coe_intCast] at y
  exact y

end
end CasselsRelations.Arith

module

public import CasselsArithmetic.TargetSquare
public import CasselsArithmetic.DetectRead
public import CasselsArithmetic.Five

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


def fiveSlot : Nat.Primes := ⟨5, by decide⟩

include h s v in
set_option maxHeartbeats 1500000 in
/-- The normalized representative realizes exactly the prescribed split bits.
Its localization at five is trivial. -/
theorem realize_split {g : J → ℕ} (t : SplitData D f g) (w : J → F)
    (H : everywhere (-2*coeffA r D) (coeffT r D) (scalar f 0 0 w)) :
    ∃ y : ψ.dual.selmerGroup (L := Loc) τ, readAt ψ τ d y fiveSlot = 0 ∧
    ∀ i, readAt ψ τ d y (sitePrime t i) = 0 ↔ w i = 0 := by
  obtain ⟨η,k⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨u,m,y,ey,_⟩ := (inSelmer_iff (V := model (coeffA r D) (coeffB r D))
    (a := -2*coeffA r D) (b := coeffT r D) ψ.dual (ψ.degree_dual.trans d)
    h.only_two.2 k τ _).mpr H
  refine ⟨y,?_,?_⟩
  · apply (read_scalar ψ τ d y k ey 5).mpr
    rw [m,map_intCast]
    exact t.at_five w 0
  · intro i
    let _ : Fact (f i).Prime := ⟨t.pr i⟩
    have eq := read_scalar ψ τ d y k ey (f i)
    rw [m,map_intCast] at eq
    exact eq.trans (target_square s v t w H i)

omit [Fintype J] in
include h in
set_option maxHeartbeats 1500000 in
/-- The marked torsion class changes just the remaining retained bit. -/
theorem realize_five {g : J → ℕ} (t : SplitData D f g) :
    ∃ y : ψ.dual.selmerGroup (L := Loc) τ, readAt ψ τ d y fiveSlot ≠ 0 ∧
    ∀ i, readAt ψ τ d y (sitePrime t i) = 0 := by
  obtain ⟨η,k⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.dual.natCard_kerCoeff_eq_degree.trans (ψ.degree_dual.trans d))
    (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨u,m,_,e⟩ := isogeny_five (V := model (coeffA r D) (coeffB r D))
    (a := -2*coeffA r D) (b := coeffT r D) ψ.dual (ψ.degree_dual.trans d) h.only_two.2 k
    (k := 4*(r.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  let y := connecting ψ.dual (L := Loc) τ (torsionT (-2*coeffA r D) (coeffT r D))
  refine ⟨y,?_,?_⟩
  · intro z
    have eq := (read_scalar ψ τ d y k e 5).mp z
    rw [m,map_ofNat] at eq
    exact no_square_norm (p := 5) (x := 5) (by norm_num) eq
  · intro i
    let _ : Fact (f i).Prime := ⟨t.pr i⟩
    apply (read_scalar ψ τ d y k e (f i)).mpr
    rw [m,map_ofNat]
    exact five_at_site t i

end
end CasselsRelations.Arith

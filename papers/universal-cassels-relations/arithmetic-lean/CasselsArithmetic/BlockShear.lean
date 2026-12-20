module

public import CasselsArithmetic.BlockBasis

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open TauCeti ContCohomology WeierstrassCurve LinearMap
variable {I : Type} [Fintype I] {o : Old I} {n r D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {G : Alt n} {h : Good s D}
    [(Xcurve s D).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic]
    (z : Chart s D τ L q h) {a : Vec r →ₗ[F] Vec n}

theorem project_vanish {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    (j : V →+ W) (b : V) (hb : b+b = 0) (i : W →+ Z)
    (inj : Function.Injective i) (p : V →+ Z) (h : ∀ y, p y = i (j y)) (x : V)
    (e : p x = 0) :
    (pureProjection j b hb).rangeRestrict (QuotientAddGroup.mk' (pairSub b hb) x) = 0 := by
  rw [h] at e
  apply Subtype.ext
  exact (projection_zero j b hb x).mpr (Or.inl (inj (e.trans (map_zero i).symm)))

/- Zero primary value gives zero after reduced projection.
Only the zero implication is needed for comparing lifts. -/
set_option maxHeartbeats 1000000 in
theorem Chart.proj_zero (y : (Xcurve s D).selmerGroup (L := Loc) τ z.ψ.dual.degree)
    (e : z.proj y = 0) : z.right (z.quot y) = 0 := by
  let φ := z.ψ.dual
  have hx := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans (φ.degree_dual.trans z.degree))
    (natCard_kummerCoeff (two_unit ℚ))
  let ξ := hx.choose
  have j : Function.Bijective ξ := hx.choose_spec
  exact project_vanish (φ.selmerGroupTorsionToDual (L := Loc) τ)
    (middle φ (L := Loc) τ z.degree (rationalT s D))
    (middle_twice φ (L := Loc) τ z.degree h.only_two.2)
    (readSel φ.dual τ ξ) (readSel_inj φ.dual τ ξ j) z.proj
    (fun x => (projection_read h φ τ z.degree ξ j x).symm) y e

theorem factor_diff {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (i : Vec n →+ V) (p : V →+ W) (l m : Vec r →+ V)
    (inj : Function.Injective i) (ex : Function.Exact i p)
    (test : ∀ x, p (l x - m x) = 0) :
    ∃! k : Vec r →+ Vec n, ∀ x, l x - m x = i (k x) := by
  have step (x : Vec r) : ∃ u, i u = l x - m x := (ex _).mp (test x)
  choose k hk using step
  have add (x y : Vec r) : k (x+y) = k x + k y := by
    apply inj
    rw [map_add,hk,hk,hk,map_add,map_add]
    abel
  refine ⟨AddMonoidHom.mk' k add,fun x => (hk x).symm,fun j t => ?_⟩
  exact AddMonoidHom.ext fun x => inj ((t x).symm.trans (hk x).symm)


theorem shear_aux {V W Y Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Y] [AddCommGroup Z]
    (i : Vec n →+ V) (p : V →+ W) (q : Y →+ V) (g : Y →+ Z) (l m : Vec r →+ Y)
    (inj : Function.Injective i) (ex : Function.Exact i p)
    (vanish : ∀ y, g y = 0 → p (q y) = 0)
    (e : ∀ x, g (l x) = g (m x)) :
    ∃! k : Vec r →+ Vec n, ∀ x, q (l x) - q (m x) = i (k x) := by
  refine factor_diff i p (q.comp l) (q.comp m) inj ex ?_
  intro x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,← map_sub]
  exact vanish _ (by rw [map_sub,e,sub_self])

set_option maxHeartbeats 900000 in
theorem Chart.shear {l m} (e : z.Above a l) (f : z.Above a m) :
    ∃! k : Vec r →+ Vec n, ∀ x, z.quot (l x) - z.quot (m x) = z.left (k x) := by
  have eq (x) : z.proj (l x) = z.proj (m x) := by
    obtain ⟨u,hu,t⟩ := e x
    obtain ⟨v,hv,j⟩ := f x
    rw [t,j,show u = v from Units.ext (hu.trans hv.symm)]
  exact shear_aux z.left z.right z.quot z.proj l m z.exact.1 z.exact.2.1 z.proj_zero eq

end Blocks42
end
end CasselsRelations.Arith

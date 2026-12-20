module

public import CasselsArithmetic.BlockLift

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open TauCeti ContCohomology WeierstrassCurve
variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {h : Good s D}
    [(Xcurve s D).IsElliptic] [(model (coeffA s D) (coeffB s D)).IsElliptic]
    (z : Chart s D τ L q h)


def Chart.quot := QuotientAddGroup.mk' (pairSub
    (middle z.ψ.dual (L := Loc) τ z.degree (rationalT s D))
    (middle_twice z.ψ.dual (L := Loc) τ z.degree h.only_two.2))

set_option maxHeartbeats 1100000 in
theorem Chart.zero_or_five (y : (Xcurve s D).selmerGroup (L := Loc) τ z.ψ.dual.degree) (e : z.right (z.quot y) = 0) :
    z.proj y = 0 ∨ ∃ u : ℚˣ, (u:ℚ) = 5 ∧ z.proj y = value u := by
  let φ := z.ψ.dual
  obtain ⟨ξ,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (φ.dual.natCard_kerCoeff_eq_degree.trans (φ.degree_dual.trans z.degree))
    (natCard_kummerCoeff (two_unit ℚ))
  have rd : z.proj y = readSel φ.dual τ ξ (φ.selmerGroupTorsionToDual (L := Loc) τ y) :=
    (projection_read h φ τ z.degree ξ j y).symm
  rw [rd]
  have p := (projection_zero (φ.selmerGroupTorsionToDual (L := Loc) τ)
    (middle φ (L := Loc) τ z.degree (rationalT s D))
    (middle_twice φ (L := Loc) τ z.degree h.only_two.2) y).mp (congrArg Subtype.val e)
  rcases p with p|p
  · rw [p,map_zero]; exact Or.inl rfl
  obtain ⟨u,hu,_,eq⟩ := isogeny_five (V := model (coeffA s D) (coeffB s D))
      (a := -2*coeffA s D) (b := coeffT s D) φ.dual (φ.degree_dual.trans z.degree) h.only_two.2 j
      (k := 4*(s.N.natAbs:ℚ)*D) (by unfold coeffT;ring)
  rw [p,middle_image φ (L := Loc) τ z.degree (rationalT s D)]
  exact Or.inr ⟨u,hu,eq⟩

theorem Chart.detect (al : Aligned o L q D) (y : (Xcurve s D).selmerGroup (L := Loc) τ z.ψ.dual.degree) (e : z.right (z.quot y) = 0)
    {x : Vec n} {u : ℚˣ} (hu : (u:ℚ) = targetRep q L x) (t : z.proj y = value u) :
    x = 0 := by
  obtain ⟨_,sp⟩ := from_aligned al
  have eq : embed L (x,0) = 0 := by
    rcases z.zero_or_five y e with hz|⟨b,b5,hb⟩
    · exact support_zero sp 0 _ hu (v := 1) (Or.inl rfl)
        (t.symm.trans (hz.trans (by simp [value])))
    · exact support_zero sp 0 _ hu (Or.inr b5) (t.symm.trans hb)
  exact congrArg Prod.fst (embed_inj L (eq.trans (map_zero _).symm))

end Blocks42
end
end CasselsRelations.Arith

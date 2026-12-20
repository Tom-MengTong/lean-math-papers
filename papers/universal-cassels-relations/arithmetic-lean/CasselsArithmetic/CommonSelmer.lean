module

public import CasselsArithmetic.AllPlaces
public import CasselsArithmetic.Ordinary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

theorem map_pair {A B : Type} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B)
    {x : A} {y : B} (hx : x+x = 0) (hy : y+y = 0) (h : e x = y) :
    (pairSub x hx).map (e : A →+ B) = pairSub y hy := by
  ext z
  rw [AddSubgroup.map_equiv_eq_comap_symm,AddSubgroup.mem_comap]
  change e.symm z = 0 ∨ e.symm z = x ↔ z = 0 ∨ z = y
  rw [← h,← e.symm_apply_eq,← map_zero e.symm,e.symm.injective.eq_iff]

variable {r s : Row} {D : ℕ} [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
  {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}
  (h : Good r D) (k : Good s D) {g : Closure} (hg : g^2 = 5)
  (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
  (v : covered o r) (w : covered o s)


/-- The same global torsion identification works simultaneously at all places. -/
def ordinaryIso (h : Good r D) (k : Good s D) (hg : g^2 = 5) (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
    (v : covered o r) (w : covered o s) (τ : Places) :
    (Xcurve r D).selmerGroup (L := Loc) τ 2 ≃+ (Xcurve s D).selmerGroup (L := Loc) τ 2 := by
  let F := explicitCoeff1 _ _ (matchTwo h k hg) continuous_of_discreteTopology
  let M := (Xcurve r D).selmerGroup (L := Loc) τ 2
  let N := (Xcurve s D).selmerGroup (L := Loc) τ 2
  let l := (F.comp M.subtype).codRestrict N
    (fun x => (transport_selmer h k hg a c b v w τ x.val).mpr x.property)
  have bij : Function.Bijective F := explicitCoeff1_bijective _ _ (matchTwo_bijective h k hg)
  refine AddEquiv.ofBijective l ⟨fun _ _ eq => Subtype.ext (bij.injective (congrArg Subtype.val eq)),?_⟩
  intro z
  obtain ⟨x,t⟩ := bij.surjective z.val
  have hx : x ∈ M := (transport_selmer h k hg a c b v w τ x).mp (t.symm ▸ z.property : F x ∈ N)
  exact ⟨⟨x,hx⟩,Subtype.ext t⟩

def pureIso (h : Good r D) (k : Good s D) (hg : g^2 = 5) (a : Aligned o L f D) (c : Certified r o.d) (b : Certified s o.d)
    (v : covered o r) (w : covered o s) (τ : Places) :
    Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl ≃+
    Ordinary (W := Xcurve s D) τ (T := rationalT s D) k.only_two.2 2 rfl := by
  refine QuotientAddGroup.congr _ _ (ordinaryIso h k hg a c b v w τ) (map_pair _ _ _ ?_)
  exact Subtype.ext (common_kummer h k hg)

end
end CasselsRelations.Arith

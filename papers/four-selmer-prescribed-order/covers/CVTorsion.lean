import CVRep

/-! Use the Kummer image of actual rational two-torsion, with no
choice of basis or assumption that the rational rank vanishes. -/
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable (W : WeierstrassCurve ℚ) [W.IsElliptic] (τ : QFinPlaces) (σ : QRealPlace)

def K₂ : W.toAffine.Point →+ Two W τ σ :=
  (W.kummerMap 2 (by norm_num)).codRestrict _ fun x => by
    rw [Tier.sel_eq]
    change Tier.forget W 2 _ ∈ Tier.localSha W τ (fun _ : Unit => σ)
    have h : W.kummerMap 2 (by norm_num) x ∈ (Tier.forget W 2).ker := by
      rw [Tier.forget,←W.range_kummerMap 2 (by norm_num)]
      exact ⟨x,rfl⟩
    rw [AddMonoidHom.mem_ker.mp h]
    exact AddSubgroup.zero_mem _

def torsionPart : AddSubgroup (Two W τ σ) :=
  (AddSubgroup.torsionBy W.toAffine.Point (↑(2:ℕ))).map (K₂ W τ σ)

theorem kum_zero (x : W.toAffine.Point) : K₂ W τ σ x = 0 ↔ ∃ y, (2:ℕ) • y = x := by
  rw [←Subtype.val_inj]
  exact WeierstrassCurve.kummerMap_eq_zero_iff (by norm_num)

theorem torsionPart_zero (x : Two W τ σ) (hx : x ∈ torsionPart W τ σ) :
    Tier.shaMap W τ (fun _ : Unit => σ) x = 0 := by
  obtain ⟨P,_,rfl⟩ := hx
  apply Subtype.ext
  change Tier.forget W 2 (W.kummerMap 2 (by norm_num) P) = 0
  apply AddMonoidHom.mem_ker.mp
  rw [Tier.forget,←W.range_kummerMap 2 (by norm_num)]
  exact ⟨P,rfl⟩

lemma torsionPart_set :
    (torsionPart W τ σ : Set _) = K₂ W τ σ '' {x | (2:ℕ) • x = 0} := by
  ext x
  simp only [torsionPart,SetLike.mem_coe,AddSubgroup.mem_map,AddSubgroup.torsionBy.nsmul_iff,
    Set.mem_image,Set.mem_ofPred_eq]

theorem RowSize.part {l k : ℤ} {p d : ℕ} (s : RowSize l k p d) (ν : Bool)
    [(model ν l k p d).IsElliptic] :
    Nat.card (torsionPart (model ν l k p d) τ σ) = 4 := by
  refine (congrArg (fun U : Set (Two (model ν l k p d) τ σ) => Nat.card ↥U)
    (torsionPart_set (model ν l k p d) τ σ)).trans ?_
  exact s.image ν (K₂ _ τ σ) (kum_zero _ τ σ)

#print axioms K₂
#print axioms torsionPart_zero
#print axioms RowSize.part
end FourSelmer.Pick

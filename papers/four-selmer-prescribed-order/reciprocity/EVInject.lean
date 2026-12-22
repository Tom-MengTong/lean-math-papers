import RCAgreement

/-! The positive divisor chart embeds into the actual cohomological
two-Selmer group, without a condition that these classes suffice. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
open scoped Classical
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}

lemma empty_of_square (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    {I : Finset ℕ} (sub : I ⊆ range m.length) (hs : IsSquare (labelOf m I : ℚ)) : I = ∅ := by
  have g := (H.in_tuple hm).restrict (supported_on sub)
  have ho : labelOf m I ∣ 1 :=
    g.sqfree.dvd_of_isSquare_mul (y:=1) (by rw [mul_one]; exact Rat.isSquare_natCast_iff.mp hs)
  refine eq_empty_of_forall_notMem fun i hi => ?_
  have ht : entry m i ∈ primes m I := mem_image_of_mem _ hi
  exact (g _ ht).1.not_dvd_one ((dvd_prod_of_mem (fun q => q) ht).trans ho)

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] [W.IsCharNeTwoNF] {U V : ℚ}
    {N t : ℕ} {d : Frame (n+1)}

theorem zero_pair (e : Family.Separated W.toAffine U V)
    (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q)
    {S : Finset ℕ × Finset ℕ} (ok : admissibleSets p N m S)
    (hx : ProductClass U V m S (0 : Two W τ σ)) : S = (∅,∅) := by
  have z : Represents (0 : Two W τ σ) U V 1 1 1 := by
    unfold Represents
    erw [show Multiplicative.ofAdd (0 : Two W τ σ) = 1 from rfl,map_one]
    exact Family.writes_one _ _ _
  unfold ProductClass Represents at hx
  unfold Represents at z
  obtain ⟨_,y,w,_,hy,hw⟩ := Family.Writes.squares z hx
    (by simp [e.factors]) (by simp [e.factors]) (by simp [e.factors])
  simp only [one_mul] at hy hw
  exact Prod.ext (empty_of_square H hm (ok.1.trans (filter_subset _ _)) ⟨w,by rw [hw,sq]⟩)
    (empty_of_square H hm (ok.2.1.trans (filter_subset _ _)) ⟨y,by rw [hy,sq]⟩)

theorem names_injective (e : Family.Separated W.toAffine U V)
    (H : Pool8 h Q) (hm : m ∈ tuples (n+1) Q) (a : Aligned t p N m d)
    (hf : Squarefree N) (ht : N.primeFactors.card = t)
    (r : Space d.a d.b →ₗ[F] Two W τ σ)
    (hr : ∀ x, ProductClass U V m (supportsOf t N m d x) (r x)) :
    Function.Injective r := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply a.sets_inj
  have hx := hr (x-y)
  rw [map_sub,hxy,sub_self] at hx
  have h0 := hr 0
  rw [map_zero] at h0
  exact (zero_pair e H hm (a.sets_ok hf ht _) hx).trans
    (zero_pair e H hm (a.sets_ok hf ht _) h0).symm

#print axioms names_injective
end FourSelmer.Pick

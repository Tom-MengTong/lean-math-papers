import XHCover

/-! Projection of full two-Selmer onto any of its charts. This is a
linear surjection, with kernel exactly the rational torsion marking. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)} [(model ν l k p (twist m)).IsElliptic]
    (q : Pool8 h Q) (hm : m ∈ tuples (n+1) Q)
    (s : RowSize l k p (twist m)) (a : Aligned (width l k p) p (affineValue l k p) m d)
    (f : Atlas τ σ ν l k p m d) (C : Covered τ σ ν l k p (twist m))
include q hm s a f C in
theorem Atlas.projection :
    ∃ π : Two (model ν l k p (twist m)) τ σ →ₗ[F] Space d.a d.b,
      (∀ x, x - f.map (π x) ∈ torsionPart _ τ σ) ∧
      (∀ v, π (f.map v) = v) ∧
      (∀ x, π x = 0 ↔ x ∈ torsionPart _ τ σ) := by
  have lift (x : Two (model ν l k p (twist m)) τ σ) :
      ∃ v, x - f.map v ∈ torsionPart _ τ σ := by
    obtain ⟨u,e⟩ := C x
    obtain ⟨v,t⟩ := (Atlas.classes q hm s a f).surjective u
    exact ⟨v,show x - (Atlas.classes q hm s a f v).val ∈ torsionPart _ τ σ by rw [t];exact e⟩
  choose j hj using lift
  have uniq (x v) (e : x-f.map v ∈ torsionPart _ τ σ) : j x = v := by
    apply (Atlas.classes q hm s a f).injective
    exact cosetRep.same (x:=x) (hj x) s e
  let r : Two (model ν l k p (twist m)) τ σ →+ Space d.a d.b :=
    { toFun := j
      map_zero' := uniq 0 0 (by simp)
      map_add' := by
        intro x y
        apply uniq
        rw [map_add,add_sub_add_comm]
        exact (torsionPart _ τ σ).add_mem (hj x) (hj y) }
  refine ⟨AddMonoidHom.toZModLinearMap 2 r,hj,fun v => uniq _ v (by simp),?_⟩
  intro x
  change j x = 0 ↔ _
  constructor
  · intro H
    simpa only [H,map_zero,sub_zero] using hj x
  exact fun e => uniq _ _ (by rwa [map_zero,sub_zero])

#print axioms Atlas.projection
end FourSelmer.Pick

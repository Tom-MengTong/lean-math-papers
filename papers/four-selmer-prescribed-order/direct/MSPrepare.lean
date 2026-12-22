import MSChart

/-! Only the radical theorem and the classical geometric formula remain
as assumptions on the first pairing. The mark comes from (L). -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p : ℕ} {l k : ℤ} {m : List ℕ} {ν : Bool} {τ : QFinPlaces} {σ : QRealPlace}
  [(model ν l k p (twist m)).IsElliptic]

def FirstOn (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (p d : ℕ)
    [(model ν l k p d).IsElliptic] : Prop :=
  ∃ D : Direct (model ν l k p d) τ σ,
    SignedOn (2*d*leftShift ν l p) (2*d*rightShift ν l k p) D

set_option maxHeartbeats 600000 in
theorem prepare_coordinates (s : RowSize l k p (twist m)) (nd : m.Nodup) (hl : m.length = n+1)
    (L : LocalL τ σ ν l k p m) (G : FirstOn τ σ ν l k p (twist m)) :
    ∃ f : Coordinates τ σ ν l k n p m, f.Named ∧ f.Comparison := by
  let d := lay (n+1) (width l k p) p (affineValue l k p) m 0
  have a : Aligned (width l k p) p (affineValue l k p) m d := laid_out _
  obtain ⟨hd,hp,hm⟩ := s.shifts ν
  have e := Family.separated hd hp hm (s.sum ν)
  obtain ⟨r,hr⟩ := L.section_map e a s.free rfl nd
  have u := L.unique_indices e a s.free rfl hl r hr
  obtain ⟨g,hg⟩ := section_mark _ (torsionPart_zero _ τ σ) (s.part τ σ ν)
    (Tier.exponent _ _ _) r u
  obtain ⟨D,H⟩ := G
  refine ⟨⟨g,D⟩,?_,H⟩
  intro x
  have hx := hr x
  erw [←hg x] at hx
  exact hx

#print axioms prepare_coordinates
end FourSelmer.Pick

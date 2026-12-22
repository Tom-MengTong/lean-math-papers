import TTDetect

/-! Canonical representatives modulo rational two-torsion, for any
choice of the second prime. Character values are actual valuation
parities of the first Kummer coordinate. -/
open FourSelmer.Flip
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {ν : Bool} {l k : ℤ} {p d r : ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    [(model ν l k p d).IsElliptic]

def detector (p r : ℕ) {u P M : ℚ} [Fact p.Prime] [Fact r.Prime]
    [(Family.curve u P M).IsElliptic] :
    Two (Family.curve u P M) τ σ →ₗ[F] F × F :=
  (vchar p).prod (vchar r)

def Pivotal.test (s : RowSize l k p d) (t : Pivotal ν l k p d r) :
    Two (model ν l k p d) τ σ →ₗ[F] F × F :=
  let _ : Fact p.Prime := ⟨s.prime⟩
  let _ : Fact r.Prime := ⟨t.prime⟩
  detector p r

variable (s : RowSize l k p d) (t : Pivotal ν l k p d r)

lemma Pivotal.test_inj {x y : Two (model ν l k p d) τ σ}
    (h : x - y ∈ torsionPart _ τ σ) (e : t.test s x = t.test s y) : x = y := by
  have b : t.test s (x-y) = 0 := by rw [map_sub,e,sub_self]
  exact sub_eq_zero.mp (t.detect s h (congrArg Prod.fst b) (congrArg Prod.snd b))

theorem Pivotal.exactly (τ : QFinPlaces) (σ : QRealPlace) :
    Function.Bijective (fun x : torsionPart (model ν l k p d) τ σ => t.test s x.val) := by
  have c := s.part τ σ ν
  let T := torsionPart (model ν l k p d) τ σ
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [show Nat.card T = 4 from c]; decide)
  let _ : Fintype T := Fintype.ofFinite T
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun x y e => Subtype.ext (t.test_inj s (T.sub_mem x.property y.property) e),?_⟩
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,c,
    Nat.card_prod,Nat.card_zmod]

theorem Pivotal.normalize (x : Two (model ν l k p d) τ σ) :
    ∃! y : Two (model ν l k p d) τ σ, x-y ∈ torsionPart _ τ σ ∧ t.test s y = 0 := by
  obtain ⟨v,hv⟩ := (t.exactly s τ σ).2 (t.test s x)
  change t.test s v.val = t.test s x at hv
  let T := torsionPart (model ν l k p d) τ σ
  have hm : x - (x-v.val) ∈ T := by rw [sub_sub_cancel]; exact v.property
  have he : t.test s (x-v.val) = 0 := by rw [map_sub,hv,sub_self]
  refine ⟨x-v.val,⟨hm,he⟩,?_⟩
  intro y hy
  apply t.test_inj s _ (hy.2.trans he.symm)
  simpa only [sub_sub_sub_cancel_left] using T.sub_mem hm hy.1

#print axioms Pivotal.exactly
#print axioms Pivotal.normalize
end FourSelmer.Pick

module

public import CasselsArithmetic.ScaleTranslate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    (s : Seed o (request o L)) (τ : Places)
    {J : Type} (rows : J → Row)
    (c : ∀ j, Certified (rows j) o.d) (v : ∀ j, covered o (rows j))

/-- The orbit here uses one seed and exactly the allowed inert batches.
Other twists in the same congruence class are not included by definition. -/
def fiber (A : Alt n) (M : J → Alt n) : Set ℕ :=
  {D | (∃ S, D = s.extend S ∧ Batch s.N 0 S) ∧ Plane.Common o L s.q D τ A ∧
    ∀ j, realized (rows j) τ n L s.q D (M j)}

include c v

theorem seed_values : ∃! M : J → Alt n, ∀ j, realized (rows j) τ n L s.q s.D (M j) := by
  choose M h using fun j => initial (c j) (v j) (aligned s) τ
  exact ⟨M,h,fun N g => funext fun j => unique_matrix (c j) (v j) (aligned s) (g j) (h j)⟩

variable {M₀ : J → Alt n} (base : ∀ j, realized (rows j) τ n L s.q s.D (M₀ j))
include base

theorem necessary (A : Alt n) (M : J → Alt n) (p : (fiber s τ rows A M).Nonempty)
    (i j : J) : M₀ i + M i = M₀ j + M j := by
  obtain ⟨D,⟨S,rfl,t⟩,_,w⟩ := p
  have fix := t.old_places (dvd_trans (by decide : 8 ∣ 40) s.forty)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have e (l : J) := signed_change (c l) (v l) τ (aligned s) (base l) S t fix
    (stable s t) (M l) (w l) x y
  change (M₀ i).val x y + (M i).val x y = (M₀ j).val x y + (M j).val x y
  rw [← e i,← e j,← add_assoc,← add_assoc,CasselsRelations.twice,CasselsRelations.twice]

/-- The exact support of simultaneous signed matrices inside the batch
family. Every allowed tuple occurs infinitely often for each common A. -/
theorem orbit (ref : J) (A : Alt n) (M : J → Alt n) :
    (fiber s τ rows A M).Infinite ↔ ∀ j, M₀ j + M j = M₀ ref + M ref := by
  constructor
  · exact fun p j => necessary s τ rows c v base A M p.nonempty j ref
  intro same
  apply (translate s τ A (M₀ ref + M ref)).mono
  rintro D ⟨_,_,q,t,u⟩
  refine ⟨t,q,fun j => ?_⟩
  have a := u (rows j) (c j) (v j) (M₀ j) (base j)
  have eq : M₀ j + (M₀ j + M j) = M j := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change (M₀ j).val x y + ((M₀ j).val x y + (M j).val x y) = _
    rw [← add_assoc,CasselsRelations.twice,zero_add]
  rwa [← same j,eq] at a

theorem repeatable (ref : J) (A : Alt n) (M : J → Alt n) :
    (fiber s τ rows A M).Nonempty ↔ (fiber s τ rows A M).Infinite :=
  ⟨fun p => (orbit s τ rows c v base ref A M).mpr
    (fun j => necessary s τ rows c v base A M p j ref),fun p => p.nonempty⟩

end Signed
end
end CasselsRelations.Arith

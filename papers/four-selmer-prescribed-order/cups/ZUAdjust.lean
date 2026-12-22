import ZUDiff

/-! Prescribing both scalar residuals of a genuine global four-lift.
The construction keeps the cochain witness in FourLift.adjust. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Bridge
open Mixed Delta FourLift
variable {X : WeierstrassCurve ℚ}
local notation "G" => AbsoluteGaloisGroup ℚ
local notation "V" => X.TorsionCoeff 2
local notation "W" => X.TorsionCoeff 4
variable {x : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)} (f : Raised x)

set_option maxHeartbeats 650000
theorem corrected (d : G → V) (c : Continuous d)
    (a : ∀ g h, g • d h - d (g*h) + d g = boundary f g h) :
    ∃ u : Lift x, ∀ g, residual u f g = d g := by
  let z := fun g => f.f g - up X (d g)
  have e : z ∈ Z1 G W := by
    refine mem_Z1_iff.mpr ⟨f.cont.sub (continuous_of_discreteTopology.comp c),?_⟩
    intro g h
    have m := congrArg (up X) (a g h)
    change up X _ = up X (boundary f g h) at m
    rw [map_add,map_sub,show up X (g • d h) = g • up X (d h) from rfl,boundary_eq] at m
    dsimp [z]
    rw [smul_sub]
    apply sub_eq_zero.mp
    exact Eq.trans (by abel : _ = (g • up X (d h) - up X (d (g*h)) + up X (d g)) -
      (g • f.f h - f.f (g*h) + f.f g)) (sub_eq_zero.mpr m)
  have w (s : G) : (2:ℕ) • z s = up X (x.val s) := by
    change (2:ℕ) • (f.f s - up X (d s)) = _
    have t : (2:ℕ) • d s = 0 :=
      Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp (d s).property)
    rw [smul_sub,f.twice,← map_nsmul,t,map_zero,sub_zero]
  refine ⟨⟨⟨z,e⟩,w⟩,fun g => inj X ?_⟩
  rw [residual_eq]
  exact sub_sub_cancel _ _

theorem prescribe [X.IsElliptic] (B : Split.Basis X)
    (i j : G → Bit) (u : Continuous i) (v : Continuous j)
    (p : ∀ g h, i h - i (g*h) + i g = test B.hp (boundary f g h))
    (q : ∀ g h, j h - j (g*h) + j g = test B.hq (boundary f g h)) :
    ∃ z : Lift x, ∀ g, test B.hp (residual z f g) = i g ∧
      test B.hq (residual z f g) = j g := by
  choose b hb using (fun r : Bit × Bit => B.onto r.1 r.2)
  let d (g : G) := b (i g,j g)
  have c : Continuous d := (continuous_of_discreteTopology (f:=b)).comp (u.prodMk v)
  have h (g : G) : test B.hp (d g) = i g ∧ test B.hq (d g) = j g := hb _
  have a (g k : G) : g • d k - d (g*k) + d g = boundary f g k := by
    rw [B.fixed]
    apply B.sep
    · rw [map_add,map_sub,(h k).1,(h (g*k)).1,(h g).1,p]
    rw [map_add,map_sub,(h k).2,(h (g*k)).2,(h g).2,q]
  obtain ⟨z,hi⟩ := corrected f d c a
  exact ⟨z,fun g => by rw [hi];exact h g⟩

#print axioms prescribe
end FourSelmer.Bridge

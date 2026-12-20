module

public import CasselsArithmetic.QuartaFactor
public import CasselsArithmetic.DeltaCancel

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Quarta
open Delta
variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K} [W.IsElliptic]
  (a : W.a₁ = 0) (b : W.a₃ = 0)
local notation "G" => AbsoluteGaloisGroup K
local notation "C" => SeparableClosure K
local notation "E" => (W⁄(SeparableClosure K))
local notation "M" => W.TorsionCoeff 2
local notation "A" => W.TorsionCoeff 4
local notation "U" => UnitsCoeff K
local notation "rP" => W.pointCoeffEquiv.symm
set_option maxHeartbeats 1600000

variable (θ : Quarta W 4)

/-- The commutator with a point of order two only tests the double of
the other argument. No formula for two points of exact order four is needed. -/
def Compatible (θ : Quarta W 4) : Prop := ∀ (u v : M) (t : A),
    (2:ℕ) • t = up W v → θ.c (up W u) t - θ.c t (up W u) = weil u v

def Section (θ : Quarta W 4) (l : M → U) : Prop :=
  (∀ (g : G) x, l (g • x) = g • l x) ∧
  ∀ x y, θ.c (up W x) (up W y) = l x + l y - l (x+y)

omit [CharZero K] in
theorem zero_on_two {l : M → U} (e : θ.Section l) (c : Z1 G M) (d : Z1 G A)
    (h : ∀ g, up W (c.val g) = d.val g) : θ.obstruction d = 0 := by
  rw [obstruction,map_eq_zero_iff _ (unitsRepH2Equiv K).injective,H2pi_eq_zero_iff,mem_B2_iff']
  refine ⟨fun g => l (c.val g),continuous_of_discreteTopology.comp
    (mem_Z1_iff.mp c.property).1,fun g k => ?_⟩
  change g • l (c.val k) - l (c.val (g*k)) + l (c.val g) = θ.c (d.val g) (g • d.val k)
  rw [← h,← h,show g • up W (c.val k) = up W (g • c.val k) from rfl,e.2,e.1,
      (mem_Z1_iff.mp c.property).2,add_comm (g • c.val k)]
  abel

theorem polar (e : θ.Compatible) {l : M → U} (s : θ.Section l)
    {x : Z1 G M} (p q : Lift x) : θ.obstruction q.a - θ.obstruction p.a = term x p q := by
  obtain ⟨z,hz,ez⟩ := cup (diff p q) x
  let d := q.a-p.a
  have hd (g : G) : up W ((diff p q).val g) = d.val g := diff_eq _ _ _
  have k := θ.zero_on_two s _ _ hd
  change _ = W.torsionWeilBrauerPairing 2 (two_unit K) _ _
  rw [← hz,← sub_zero (θ.obstruction q.a - θ.obstruction p.a),← k,← sub_eq_zero,
    obstruction,obstruction,obstruction,← map_sub,← map_sub,← map_sub,
    map_eq_zero_iff _ (unitsRepH2Equiv K).injective]
  change H2pi _ _ (θ.factor q.a - θ.factor p.a - θ.factor d - z) = 0
  rw [QuotientAddGroup.mk'_apply,H2pi_eq_zero_iff,mem_B2_iff']
  refine ⟨fun g => -θ.c (p.a.val g) (d.val g),?_,fun g h => ?_⟩
  · exact ((continuous_of_discreteTopology (f:=fun v : A × A => θ.c v.1 v.2)).comp
      ((mem_Z1_iff.mp p.a.property).1.prodMk (mem_Z1_iff.mp d.property).1)).neg
  have h₂ : (2:ℕ) • (g • p.a.val h) = up W (g • x.val h) := by
    rw [smul_comm,p.twice];rfl
  have w := e ((diff p q).val g) _ _ h₂
  rw [hd] at w
  change g • (-θ.c (p.a.val h) (d.val h)) - -θ.c (p.a.val (g*h)) (d.val (g*h)) +
    -θ.c (p.a.val g) (d.val g) =
    θ.c (q.a.val g) (g • q.a.val h) - θ.c (p.a.val g) (g • p.a.val h) -
      θ.c (d.val g) (g • d.val h) - z.val (g,h)
  have eq (t : G) : q.a.val t = p.a.val t + d.val t := by
    change _ = p.a.val t + (q.a.val t - p.a.val t)
    abel
  rw [ez,← w,eq,eq,smul_add,θ.exchange,smul_neg,← θ.equiv,(mem_Z1_iff.mp p.a.property).2,
    (mem_Z1_iff.mp d.property).2,add_comm (g • p.a.val h),add_comm (g • d.val h)]
  abel

end Quarta
end
end CasselsRelations.Arith

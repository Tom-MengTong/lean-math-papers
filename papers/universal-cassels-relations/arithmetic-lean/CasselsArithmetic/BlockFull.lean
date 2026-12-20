module

public import CasselsArithmetic.BlockBasis
public import CasselsArithmetic.ScaleOrbit

@[expose] public section
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame Classical
noncomputable section
namespace Blocks42

open WeierstrassCurve LinearMap
variable {I : Type} [Fintype I] {o : Old I} {n D : ℕ} {L : Tail n I}
    {q : Site n I → ℕ} {s : Row} {τ : Places} {G K : Alt n}

/-- When H vanishes, the kernel coordinates exhaust the ordinary pure
group. FourValue is evaluated on the displayed representatives. -/
def Full (s : Row) (D : ℕ) (τ : Places) (L : Tail n I) (q : Site n I → ℕ) (K : Alt n) : Prop :=
  ∃ h : Good s D,
    let _ : (Xcurve s D).IsElliptic := h.elliptic.2
    let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := h.elliptic.1
    ∃ z : Chart s D τ L q h, Function.Bijective z.left ∧
      ∀ x y t, MS.FourValue (Xcurve s D) τ (z.into x) (z.into y) t ↔
        ZMod.toRatAddCircle 2 (K.val x y) = t

set_option maxHeartbeats 1300000 in
theorem full (c : Certified s o.d) (w : covered o s) (al : Aligned o L q D)
    (p : Plane.Common o L q D τ G) (nd : ker G.val = ⊥)
    (k : Signed.realized s τ n L q D K) : Full s D τ L q K := by
  have h := good_certified c al.admissible.1
  let _ : (Xcurve s D).IsElliptic := h.elliptic.2
  let _ : (model (coeffA s D) (coeffB s D)).IsElliptic := h.elliptic.1
  obtain ⟨z⟩ := chart_exists h k
  refine ⟨h,z,?_,z.restriction c w al k⟩
  let a : Vec 0 →ₗ[F] Vec n := 0
  have i : Function.Injective a := fun _ _ _ => Subsingleton.elim _ _
  have d : ker G.val = range a := by rw [nd]; exact LinearMap.range_zero.symm
  obtain ⟨l,e⟩ := z.section_exists c w al p d
  refine ⟨z.exact.1,fun y => ?_⟩
  obtain ⟨⟨x,t⟩,rfl⟩ := (z.basis c w al p i d e).surjective y
  refine ⟨x,?_⟩
  change z.left x = z.left x + z.quot (l t)
  rw [Subsingleton.elim t 0,map_zero,map_zero,add_zero]

/-- Unconditional simultaneous realization with H zero. All matrices
are translated by one prescribed increment in the same family. -/
theorem full_batch (seed : Seed o (request o L)) (τ : Places) (even : Even n) (C : Alt n) :
    Set.Infinite {D | Admissible o D ∧ Aligned o L seed.q D ∧
      ∀ s : Row, Certified s o.d → covered o s →
        ∃ M, Signed.realized s τ n L seed.q seed.D M ∧ Full s D τ L seed.q (M+C)} := by
  let a : Vec 0 →ₗ[F] Vec n := 0
  have i : Function.Injective a := fun _ _ _ => Subsingleton.elim _ _
  obtain ⟨G,rad⟩ := prescribed_radical a i (by simpa using even)
  have nd : ker G.val = ⊥ := rad.trans LinearMap.range_zero
  apply (Signed.translate seed τ G C).mono
  rintro D ⟨adm,al,p,_,move⟩
  refine ⟨adm,al,fun s c w => ?_⟩
  obtain ⟨M,h⟩ := Signed.initial c w (aligned seed) τ
  exact ⟨M,h,full c w al p nd (move s c w M h)⟩

end Blocks42
end
end CasselsRelations.Arith

module

public import CasselsArithmetic.ScaleAll

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
open Isogeny.Hom (ofIsogeny)
namespace Signed

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}
    {r : Row} {f : Site n I → ℕ} {D : ℕ} {τ : Places} {A B : Alt n}

/-- Taking an empty update compares independently chosen realizations. -/
theorem unique_matrix (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D)
    (u : realized r τ n L f D A) (w : realized r τ n L f D B) : A = B := by
  have t : Batch (o.M*D) 0 ∅ := ⟨by simp,by rw [Finset.prod_empty]⟩
  have fix := t.old_places (dvd_trans (by decide : 8 ∣ 40)
    (dvd_trans o.dvd (dvd_mul_right _ _)))
  have step := signed_change c v τ a u ∅ t fix
  simp only [Finset.prod_empty,Nat.mul_one] at step
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  simpa [CasselsRelations.Primes.change] using step a B w x y

theorem unique_initial (c : Certified r o.d) (v : covered o r) (a : Aligned o L f D)
    (τ : Places) : ∃! K, realized r τ n L f D K := by
  obtain ⟨K,p⟩ := initial c v a τ
  exact ⟨K,p,fun _ w => unique_matrix c v a w p⟩

/-- Prescribe the common matrix and translate every opposite matrix
by the same independent increment, keeping all split labels fixed. -/
theorem translate (s : Seed o (request o L)) (τ : Places) (A C : Alt n) :
    Set.Infinite {D | Admissible o D ∧ Aligned o L s.q D ∧ Plane.Common o L s.q D τ A ∧
      (∃ S, D = s.extend S ∧ Batch s.N 0 S) ∧
      ∀ r : Row, Certified r o.d → covered o r →
        ∀ K, realized r τ n L s.q s.D K → realized r τ n L s.q D (K+C)} := by
  obtain ⟨A₀,p⟩ := Plane.shared_pairing (aligned s) τ
  apply (infinite_adjustments s A₀ 0 A C).mono
  rintro D ⟨adm,S,rfl,h,mv⟩
  have u := stable s h
  have fix := h.old_places (dvd_trans (by decide : 8 ∣ 40) s.forty)
  refine ⟨adm,u,?_,⟨S,rfl,h⟩,?_⟩
  · obtain ⟨A',q⟩ := Plane.shared_pairing u τ
    intro r c v
    have eq : A = A' := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      exact (mv x y 0 0 0 0).1.symm.trans
        (Twist.matrix c v (aligned s) u (Twist.of_batch s h) (p r c v).2 (q r c v).2 x y)
    rw [eq]
    exact q r c v
  intro r c v K M
  obtain ⟨K',q⟩ := initial c v u τ
  have eq : K+C = K' := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have z : change S (sourceRep s.q L x) (sourceRep s.q L y) = C.val x y := by
      exact (zero_add _).symm.trans (mv x y _ 0 _ 0).2
    change K.val x y + C.val x y = _
    rw [← z]
    exact signed_change c v τ (aligned s) M S h fix u K' q x y
  rw [eq]
  exact q

end Signed
end
end CasselsRelations.Arith

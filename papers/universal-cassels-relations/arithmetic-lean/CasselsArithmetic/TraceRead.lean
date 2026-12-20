module

public import CasselsArithmetic.TraceExtract

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

theorem absolute_W (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i)) :
    (∃ a : ℤ, (∏ i, |(b i).W|) = a^2) ↔
    ∀ j, (∑ i, parity (o.p j) (b i).W) = 0 := by
  have n (i : J) := Int.natAbs_ne_zero.mp (c i).w_ne
  have v (p : ℕ) : parity p (∏ i, |(b i).W|) = ∑ i, parity p (b i).W := by
    rw [sum _ fun i => abs_ne_zero.mpr (n i)]
    simp only [parity,← Int.natCast_natAbs,Int.natAbs_natCast]
  constructor
  · rintro ⟨a,t⟩ j
    rw [← v,t,square]
  intro h
  apply square_of_all (Finset.prod_pos fun i _ => abs_pos.mpr (n i))
  intro p hp
  rw [v]
  by_cases e : ∃ i, o.p i = p
  · obtain ⟨i,rfl⟩ := e
    exact h _
  apply Finset.sum_eq_zero
  intro i _
  exact zero_of_coprime hp (hp.coprime_iff_not_dvd.mpr fun l =>
    e (exists_old o hp ((c i).atW p hp l).1 (w i p hp (Or.inl l))))

open Mixed
local notation "G" => AbsoluteGaloisGroup ℚ

theorem read_mask (a : I → F) {u : I → F} {σ : G} (h : ∀ i, Mixed.Reads σ (o.p i) (u i)) :
    Mixed.Reads σ (mask o a) (∑ i, a i * u i) := by
  rw [mask,Int.cast_prod]
  apply Mixed.Reads.prod
  intro i _
  rcases binary (a i) with e|e
  · simp only [e,select,ite_true,Int.cast_one,zero_mul]
    exact ⟨1,by simp,by simp⟩
  simpa [select,e] using h i

theorem read_diag {g : Closure} (hg : g^2 = 5)
    (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))
    {z : ℤ} (j : (∏ i, (b i).N) = z^2) {u : I → F} {σ : G}
    (e : σ g = g) (h : ∀ i, Mixed.Reads σ (o.p i) (u i))
    {a : F} (f : Mixed.Reads σ (∏ i, Z (b i) g) a) :
    a = ∑ i, H o b i * u i := by
  obtain ⟨s⟩ := make c j
  obtain ⟨x,y,k⟩ := s.extract c w
  have m := f.mul (read_mask (H o b) h)
  have n : (∏ i, rowVal (b i) g) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => row_ne (Int.natAbs_ne_zero.mp (c i).n_ne) hg)
  have r : (mask o (H o b):Closure) ≠ 0 := by exact_mod_cast (mask_pos _ _).ne'
  have a₀ : Mixed.Reads σ ((∏ i, rowVal (b i) g) * (mask o (H o b):Closure)) 0 := by
    rw [k _ hg]
    exact Mixed.Reads.square (by simp [e])
  exact add_right_cancel ((m.unique a₀ (mul_ne_zero n r)).trans (twice _).symm)

end Trace
end
end CasselsRelations.Arith

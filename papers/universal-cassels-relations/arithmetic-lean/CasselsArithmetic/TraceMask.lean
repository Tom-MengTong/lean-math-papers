module

public import CasselsArithmetic.TraceSplit

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

theorem pr (o : Old I) (i : I) : (o.p i).Prime := o.sys.prime i (Finset.mem_univ i)

theorem not_five (o : Old I) (i : I) : o.p i ≠ 5 := by
  intro t
  have e := o.sys.cop i (Finset.mem_univ i)
  rw [t] at e
  exact (by decide : ¬Nat.Coprime 5 40) e

def select (p : ℕ) (a : F) : ℤ := if a = 0 then 1 else (p:ℤ)
def mask (o : Old I) (a : I → F) := ∏ i, select (o.p i) (a i)
def H (o : Old I) (b : J → Row) (i : I) : F := ∑ j, orient (o.p i) (b j)

theorem select_pos {p : ℕ} (r : p.Prime) (a : F) : 0 < select p a := by
  unfold select
  split
  · decide
  · exact_mod_cast r.pos

theorem mask_pos (o : Old I) (a : I → F) : 0 < mask o a :=
  Finset.prod_pos (fun i _ => select_pos (pr o i) (a i))

theorem select_bit {p q : ℕ} (r : p.Prime) (s : q.Prime) (a : F) :
    parity p (select q a) = if p = q then a else 0 := by
  rcases binary a with rfl|rfl
  · simp [select,parity]
  · simpa [select] using prime_bit r s

theorem mask_at (o : Old I) (a : I → F) (i : I) : parity (o.p i) (mask o a) = a i := by
  unfold mask
  rw [sum _ (fun j => (select_pos (pr o j) (a j)).ne'),Finset.sum_eq_single i]
  · rw [select_bit (pr o i) (pr o i),ite_eq_left rfl]
  · intro j _ ne
    rw [select_bit (pr o i) (pr o j)]
    exact ite_eq_right (fun h => ne (o.sys.inj (Finset.mem_univ j) (Finset.mem_univ i) h.symm))
  · simp

theorem mask_out (o : Old I) (a : I → F) {p : ℕ} (r : p.Prime) (e : ∀ i, o.p i ≠ p) :
    parity p (mask o a) = 0 := by
  unfold mask
  rw [sum _ (fun i => (select_pos (pr o i) (a i)).ne')]
  exact Finset.sum_eq_zero fun i _ => (select_bit r (pr o i) (a i)).trans (ite_eq_right (e i).symm)

theorem Data.class_eq (s : Data b) (c : ∀ i, Certified (b i) o.d)
    (w : ∀ i, covered o (b i)) :
    ∃ z : ℤ, s.C * (mask o (H o b) * select 5 (parity 5 s.C)) = z^2 := by
  have m := mask_pos o (H o b)
  have five : Nat.Prime 5 := by decide
  have n := select_pos five (parity 5 s.C)
  apply congruent_square s.cp (mul_pos m n)
  intro p hp
  rw [mult p m.ne' n.ne',select_bit hp five]
  by_cases t : p = 5
  · subst p
    rw [mask_out _ _ five (not_five o),zero_add,ite_eq_left rfl]
  rw [ite_eq_right t,add_zero]
  by_cases u : ∃ i, o.p i = p
  · obtain ⟨i,rfl⟩ := u
    let _ : Fact (o.p i).Prime := ⟨hp⟩
    rw [mask_at]
    exact s.orient c t
  have k : ¬p ∣ (∏ i, (b i).N).natAbs := by
    rw [Int.natAbs_prod]
    apply hp.coprime_iff_not_dvd.mp
    apply Nat.Coprime.prod_right
    intro i _
    exact hp.coprime_iff_not_dvd.mpr fun l =>
      u (exists_old o hp ((c i).atN p hp l).1 (w i p hp (Or.inr l)))
  rw [mask_out _ _ hp (not_exists.mp u),s.support hp t k]

end Trace
end
end CasselsRelations.Arith

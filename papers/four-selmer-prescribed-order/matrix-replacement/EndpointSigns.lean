import AffineScope

/-! For a deleted tuple generate the entire coefficient model from two
source supports and the borrowed target. Only the support of a target
meeting its own source needs an additional sign. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {h n p q : ℕ} {Q P : Finset ℕ} {r : List ℕ} {l k : ℤ}
  {Θ : Type}

structure Ends (r : List ℕ) where
  I : Finset ℕ
  J : Finset ℕ
  T : Finset ℕ
  subI : I ⊆ r.toFinset
  subJ : J ⊆ r.toFinset
  subT : T ⊆ r.toFinset

namespace Ends
variable (e : Ends r) (a : ReadingTable) (d : Scope P Q l k h) (hr : r ∈ tuples n Q)
  (y : Part (n+1) h) (j : Fin (n+1)) (S : Finset ℕ) (lab : ℕ → Θ)

def gate (a : ReadingTable) (d : Scope P Q l k h) (j : Fin (n+1)) : Gate Q l k where
  allow q := putAt j (r,q) ∈ tuples (n+1) Q
  const q := a.wSign e.I q * a.ySign e.J q
  bound q _ _ := by simp
  slope q h _ := d.slope q h

def row (a : ReadingTable) (d : Scope P Q l k h) (hr : r ∈ tuples n Q)
    (y : Part (n+1) h) (j : Fin (n+1)) (S : Finset ℕ) (lab : ℕ → Θ) :
    Sources (e.gate a d j) y where
  Θ := Θ
  lab := lab
  S := S
  col p := bitsAt (y.1.val+1) (affineValue l k p)
  W := reading a.root h e.I
  Y p := extended (a.yRead h e.J (affineValue l k p))
  a := a.wSign e.I
  b := extended (a.ySign e.J)
  borrowed := modulus e.T
  const _ hq _ := by
    rw [extended_prime _ (d.pool.basic _ hq).1]; rfl
  mult p _ q hq live := by
    have ht := d.pool.basic.restrict (deleted_support hr e.subT)
    have hp := (d.pool.basic _ hq).1
    have ne : q ∉ e.T := fun he => outside d.pool hr live.1 (e.subT he)
    rw [extended_mul _ ht hp ne,extended_mul _ ht hp ne]
    ring
  fixed _ _ := unit_mul (extended_le (a.yRead_le _ _ _) _)
    (extended_le (fun _ => by simp) _)
  bound _ _ _ _ _ := unit_mul (reading_le _ _ _ _ _) (extended_le (a.yRead_le _ _ _) _)

theorem W_eq :
    (e.row a d hr y j S lab).W p q * (e.row a d hr y j S lab).a q =
      a.W h e.I p q := rfl

theorem Y_eq (hm : putAt j (r,q) ∈ tuples (n+1) Q) :
    let z := e.row a d hr y j S lab
    z.Y p (q*z.borrowed) * z.b (q*z.borrowed) =
      ∏ t ∈ insert q e.T, a.Y h e.J (affineValue l k p) t := by
  have ht : Pool ⌊cutoff h⌋₊ (insert q e.T) := by
    apply d.pool.basic.restrict
    intro t he
    refine ((mem_tuples _ _ _).mp hm).2.1 t ((insertion hr j q).mem_iff.mpr ?_)
    exact (mem_insert.mp he).elim (fun eq => by simp [eq]) fun h =>
      List.mem_cons_of_mem _ (List.mem_toFinset.mp (e.subT h))
  have hh : modulus (insert q e.T) = q * modulus e.T := by
    rw [modulus,prod_insert (show q ∉ e.T from fun h => outside d.pool hr hm (e.subT h))]
    rfl
  simp only [row,←hh,extended_at _ ht,ReadingTable.Y,prod_mul_distrib]

theorem at_new (hq : q ∈ Q) (hm : putAt j (r,q) ∈ tuples (n+1) Q) :
    (e.row a d hr y j S lab).Y p q =
      reading a.root h e.J (affineValue l k p) q := by
  have he : q ∉ e.J := fun ht => outside d.pool hr hm (e.subJ ht)
  simp only [row,extended_prime _ (d.pool.basic _ hq).1,ReadingTable.yRead,ite_eq_right he]

#print axioms row
#print axioms Y_eq
end Ends
end
end FourSelmer.NormGrid

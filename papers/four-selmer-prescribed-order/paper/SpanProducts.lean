import Columns
import Loss

/-! If the selected columns fail to span, a smaller factor is a
witness for the analytic count. This step has no analytic hypotheses. -/

open Finset
namespace FourSelmer
noncomputable section

variable {n Y M : ℕ} {l : List ℕ}

private theorem subproduct_gt_one {R : Finset ℕ} (hR : R ⊆ n.primeFactors)
    (hr : R.Nonempty) : 1 < modulus R := by
  have hp : 0 < modulus R := prod_pos fun p h =>
    (Nat.prime_of_mem_primeFactors (hR h)).pos
  obtain ⟨s,hs⟩ := hr
  exact (Nat.prime_of_mem_primeFactors (hR hs)).one_lt.trans_le
    (Nat.le_of_dvd hp (dvd_prod_of_mem (fun i => i) hs))

theorem split_of_failure (hs : Squarefree n) (hc : ∀ q ∈ l, n.Coprime q)
    (hf : ¬ Spans n l) :
    ∃ g u : ℕ, n = g*u ∧ 1 < g ∧ g ≤ u ∧
      ∀ q ∈ l, ¬ (jacobiSym (g:ℤ) q = -1 ∧ jacobiSym (u:ℤ) q = -1) := by
  obtain ⟨R,hR,hr,ht,H⟩ := support_of_failure hs hc hf
  let a := modulus R
  let b := modulus (n.primeFactors \ R)
  have ha : 1 < a := subproduct_gt_one hR hr
  have hb : 1 < b := subproduct_gt_one sdiff_subset ht
  have hn : n = a*b := by
    rw [mul_comm]
    exact (prod_sdiff hR).trans (Nat.prod_primeFactors_of_squarefree hs) |>.symm
  have hnone (q : ℕ) (hq : q ∈ l) :
      ¬ (jacobiSym (a:ℤ) q = -1 ∧ jacobiSym (b:ℤ) q = -1) := by
    rintro ⟨hx,hy⟩
    have he : jacobiSym (n:ℤ) q = 1 := by
      rw [hn,Int.natCast_mul,jacobiSym.mul_left,hx,hy]
      norm_num
    have : (-1:ℤ) = 1 := hx.symm.trans (H q hq he)
    contradiction
  rcases le_total a b with h|h
  · exact ⟨a,b,hn,ha,h,hnone⟩
  · exact ⟨b,a,hn.trans (mul_comm _ _),hb,h,fun q hq hh => hnone q hq hh.symm⟩

theorem bad_of_failure (Q : Finset ℕ) (hy : n ≤ Y) (hs : Squarefree n)
    (ho : Odd n) (hm : M.Coprime n) (hc : ∀ q ∈ l, n.Coprime q)
    (hf : ¬ Spans n l) : n ∈ badProducts Q Y (factors M Y) l := by
  obtain ⟨g,u,rfl,hg,hu,H⟩ := split_of_failure hs hc hf
  have hmem : g ∈ factors M Y := mem_factors.mpr
    ⟨hg,(Nat.mul_le_mul_left _ hu).trans hy,hs.of_mul_left,
      (Nat.odd_mul.mp ho).1,(Nat.coprime_mul_iff_right.mp hm).1⟩
  refine product_witness hmem (by omega) hy ?_
  intro q hq _ hneg
  have hn := symbol_nonzero (Nat.coprime_mul_iff_left.mp (hc q hq)).2
  rcases jacobiSym.trichotomy (u:ℤ) q with e|e|e
  · exact False.elim (hn e)
  · exact e
  · exact False.elim (H q hq ⟨hneg,e⟩)

#print axioms split_of_failure
#print axioms bad_of_failure
end
end FourSelmer

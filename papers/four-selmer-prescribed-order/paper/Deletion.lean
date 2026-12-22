import Cliques
import Mathlib.Data.List.InsertIdx

/-! Moving any designated position, with no symmetry assumption
on the summand. An inadmissible extension contributes exactly zero. -/
open Finset
namespace FourSelmer.Replace
noncomputable section
variable {n : ℕ} {Q : Finset ℕ}

def removeAt (j : ℕ) (l : List ℕ) := (l.eraseIdx j, l[j]?.getD 0)
def putAt (j : ℕ) (z : List ℕ × ℕ) := z.1.insertIdx j z.2

theorem remove_mem {l : List ℕ} (hl : l ∈ tuples (n+1) Q) (j : Fin (n+1)) :
    removeAt j l ∈ tuples n Q ×ˢ Q := by
  obtain ⟨hlen,hm,hp⟩ := (mem_tuples _ _ _).mp hl
  have hj : j.val < l.length := hlen.symm ▸ j.isLt
  have hsub := List.eraseIdx_sublist l j.val
  refine mem_product.mpr ⟨(mem_tuples _ _ _).mpr ⟨?_,?_,?_⟩,?_⟩
  · simp only [removeAt,List.length_eraseIdx_of_lt hj,hlen,Nat.add_sub_cancel]
  · exact fun p h => hm p (hsub.subset h)
  · exact hp.sublist hsub
  · simpa [removeAt,List.getElem?_eq_getElem hj] using hm _ (List.getElem_mem hj)

theorem put_remove {l : List ℕ} (hl : l ∈ tuples (n+1) Q) (j : Fin (n+1)) :
    putAt j (removeAt j l) = l := by
  have hj : j.val < l.length := by rw [((mem_tuples _ _ _).mp hl).1]; exact j.isLt
  simpa only [putAt,removeAt,List.getElem?_eq_getElem hj,Option.getD_some] using
    List.insertIdx_eraseIdx_getElem hj

theorem remove_put {l : List ℕ} (hl : l ∈ tuples n Q)
    (j : Fin (n+1)) (q : ℕ) : removeAt j (putAt j (l,q)) = (l,q) := by
  have hj : j.val ≤ l.length := by rw [((mem_tuples _ _ _).mp hl).1]; omega
  simp [removeAt,putAt,List.getElem?_insertIdx_self,hj]

def extendZero (Q : Finset ℕ) (j : Fin (n+1)) (f : List ℕ → ℝ)
    (l : List ℕ) (q : ℕ) : ℝ :=
  if putAt j (l,q) ∈ tuples (n+1) Q then f (putAt j (l,q)) else 0

theorem moving_sum (Q : Finset ℕ) (j : Fin (n+1)) (f : List ℕ → ℝ) :
    ∑ l ∈ tuples (n+1) Q, f l =
      ∑ l ∈ tuples n Q, ∑ q ∈ Q, extendZero Q j f l q := by
  let S := (tuples n Q ×ˢ Q).filter fun z => putAt j z ∈ tuples (n+1) Q
  have he : ∑ l ∈ tuples (n+1) Q, f l = ∑ z ∈ S, f (putAt j z) := by
    refine sum_bij' (fun l _ => removeAt j l) (fun z _ => putAt j z)
      (fun l hl => mem_filter.mpr ⟨remove_mem hl j,by rwa [put_remove hl]⟩)
      (fun _ hz => (mem_filter.mp hz).2) (fun _ hl => put_remove hl j) ?_
      (fun _ hl => (congrArg f (put_remove hl j)).symm)
    rintro ⟨l,q⟩ hz
    exact remove_put (mem_product.mp (mem_filter.mp hz).1).1 j q
  rw [he]
  unfold S
  rw [sum_filter, sum_product]
  rfl

theorem moving_bound (Q : Finset ℕ) (j : Fin (n+1)) (f : List ℕ → ℝ)
    {B : ℝ} (h : ∀ l ∈ tuples n Q, ∑ q ∈ Q, extendZero Q j f l q ≤ (Q.card:ℝ) * B) :
    ∑ l ∈ tuples (n+1) Q, f l ≤ count n Q * ((Q.card:ℝ) * B) := by
  rw [moving_sum Q j]
  simpa only [sum_const,nsmul_eq_mul,count] using sum_le_sum h

#print axioms moving_sum
#print axioms moving_bound
end
end FourSelmer.Replace

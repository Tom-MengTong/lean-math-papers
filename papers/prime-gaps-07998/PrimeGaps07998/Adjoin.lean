import PrimeGaps07998.FineTotal

/-! Adjoin a labeled coordinate to a finite family without identifying equal integer values. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {f : Weights ι} {S : Finset ℕ} {L : ℝ}

def addCoord {α : Type} (z : α) (a : ι → α) : Option ι → α := fun i => i.elim z a

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_none {α : Type} (z : α) (a : ι → α) : addCoord z a none = z := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem add_some {α : Type} (z : α) (a : ι → α) (i : ι) :
    addCoord z a (some i) = a i := rfl

theorem coord_mem {x : Tuple (Option ι)} :
    x ∈ full (addCoord S A) ↔ x none ∈ S ∧ (fun i => x (some i)) ∈ full A := by
  rw [mem_full,mem_full]
  exact ⟨fun h => ⟨h none,fun i => h (some i)⟩,fun h i =>
    match i with | none => h.1 | some j => h.2 j⟩

theorem add_mem {n : ℕ} {x : Tuple ι} (hn : n ∈ S) (hx : x ∈ full A) :
    addCoord n x ∈ full (addCoord S A) := coord_mem.mpr ⟨hn,hx⟩

theorem adjoin_sum (S : Finset ℕ) (A : Sets ι) (F : Tuple (Option ι) → ℝ) :
    (∑ x ∈ full (addCoord S A), F x) =
      ∑ n ∈ S, ∑ u ∈ full A, F (addCoord n u) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (x none,fun i => x (some i))) (fun v _ => addCoord v.1 v.2)
    (fun x hx => mem_product.mpr (coord_mem.mp hx)) (fun v hv =>
      coord_mem.mpr (mem_product.mp hv)) ?_ (fun _ _ => rfl) ?_
  · intro x _
    funext i; cases i <;> rfl
  intro x _
  have he : addCoord (x none) (fun i => x (some i)) = x := by
    funext i;cases i <;> rfl
  exact congrArg F he.symm

omit [DecidableEq ι] in
theorem adjoin_prod (m : ℕ) (u : Tuple ι) :
    prodAt univ (addCoord m u) = m * prodAt univ u := by
  simp only [prodAt,Fintype.prod_option,add_none,add_some]

omit [DecidableEq ι] in
theorem adjoin_weight (m : ℕ) (u : Tuple ι) (v : ℕ → ℝ) (f : Weights ι) :
    wtAt univ (addCoord v f) (addCoord m u) = v m * wtAt univ f u := by
  simp only [wtAt,Fintype.prod_option,add_none,add_some]

end PrimeGaps.HB

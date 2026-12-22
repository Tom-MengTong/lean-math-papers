import QMesh
/-! At any fixed distance from the arc center the permitted inverse
residues form a translated interval. -/
open Finset
namespace FourSelmer.Arc.Farey
noncomputable section
variable {P M : ℕ}

def side {A : Type} [Neg A] (b : Bool) (x : A) := if b then -x else x
def within (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) (a : (ZMod l.val)ˣ) : Prop :=
  j < M / width l (side b a)
instance withinDec (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) (a : (ZMod l.val)ˣ) :
    Decidable (within M l b j a) := by unfold within; infer_instance

lemma section_exists (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) :
    ∃ k : ℕ, k ≤ l.val ∧ ∀ a : (ZMod l.val)ˣ,
      within M l b j a ↔ k ≤ ((P:ZMod l.val) + side b (↑a⁻¹ : ZMod l.val)).val := by
  let f (n : ℕ) := M / (l.val * (l.val + (P - n)))
  have hf : Monotone f := by
    intro x y h
    unfold f
    exact Nat.div_le_div_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.sub_le_sub_left h P) _)) (Nat.mul_pos (den_pos l) (Nat.add_pos_left (den_pos l) _))
  let g (n : ℕ) := j < f n ∨ l.val ≤ n
  have h : ∃ n : ℕ, g n := ⟨l.val,.inr le_rfl⟩
  classical
  refine ⟨Nat.find h,Nat.find_min' h (Or.inr le_rfl),?_⟩
  intro a
  have he : (↑(side b a)⁻¹ : ZMod l.val) = side b (↑a⁻¹ : ZMod l.val) := by
    cases b <;> simp [side]
  let z := (P:ZMod l.val) + side b (↑a⁻¹ : ZMod l.val)
  simp only [within,width,step,he]
  change j < f z.val ↔ Nat.find h ≤ z.val
  refine ⟨fun h' => Nat.find_min' h (.inl h'),?_⟩
  intro hk
  rcases Nat.find_spec h with hh|hh
  · exact hh.trans_le (hf hk)
  · exact False.elim (z.val_lt.not_ge (hh.trans hk))

lemma span_le (N : ℕ) (l : Den P) (a : (ZMod l.val)ˣ) :
    N * P^2 / width l a ≤ N * P / l.val := by
  have hl := den_pos l
  have hp := hl.trans_le (den_le l)
  apply (Nat.le_div_iff_mul_le hl).mpr
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc]
  have he : l.val * P ≤ width l a := Nat.mul_le_mul_left _ (step_big l a).le
  exact le_trans (Nat.mul_le_mul_left _ he)
    ((Nat.div_mul_le_self _ (width l a)).trans (by rw [mul_assoc,sq]))

def offset (M j : ℕ) (b : Bool) : ℝ := if b then -((j:ℝ)+1)/M else (j:ℝ)/M
def sliceSum (M : ℕ) (l : Den P) (b : Bool) (j : ℕ) (f : ℝ → ℂ) :=
  ∑ a : (ZMod l.val)ˣ,
    if within M l b j a then f (posZ (a:ZMod l.val) + offset M j b) else 0

lemma range_cut {m n : ℕ} (h : m ≤ n) (f : ℕ → ℂ) :
    ∑ i ∈ range m, f i = ∑ i ∈ range n, if i < m then f i else 0 := by
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  omega

lemma decomp (P N : ℕ) (f : ℝ → ℂ) :
    sweep P (N * P^2) f =
      ∑ l : Den P, ∑ j ∈ range (N * P / l.val),
        (sliceSum (N * P^2) l false j f + sliceSum (N * P^2) l true j f) := by
  rw [sweep,Fintype.sum_sigma]
  apply sum_congr rfl
  intro l _
  unfold sliceSum
  conv_rhs => rw [sum_add_distrib,sum_comm,sum_comm (s:=range (N * P / l.val)),←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [upper,lower,range_cut (span_le N l a),range_cut (span_le N l (-a))]
  simp only [middle,within,side,offset,Bool.false_eq_true,↓reduceIte,neg_div,←sub_eq_add_neg]

#print axioms section_exists
#print axioms decomp
end
end FourSelmer.Arc.Farey

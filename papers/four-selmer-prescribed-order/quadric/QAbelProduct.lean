import QAbelLine

/-! Four independent summations by parts and their cost. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Smooth
noncomputable section

abbrev Weight := Four (ℝ → ℂ)
def Regular (w : Weight) := (ContDiff ℝ 1 w.1.1 ∧ ContDiff ℝ 1 w.1.2) ∧
  (ContDiff ℝ 1 w.2.1 ∧ ContDiff ℝ 1 w.2.2)

def mesh (P : ℕ) : Finset (Four ℕ) :=
  let s := range (4*P+1)
  (s ×ˢ s) ×ˢ (s ×ˢ s)

def piece (F : Form) (j : Four ℕ) :=
  Rect.mk F ((j.1.1+1,j.1.2+1),(j.2.1+1,j.2.2+1))
def whole (F : Form) := Rect.mk F (full F.P)

def coefficient (w : Weight) (P : ℕ) (j : Four ℕ) :=
  (changeAt w.1.1 P j.1.1 * changeAt w.1.2 P j.1.2) *
  (changeAt w.2.1 P j.2.1 * changeAt w.2.2 P j.2.2)

def weight (w : Weight) (P : ℕ) (x : Pt) :=
  (w.1.1 (x.1.1/P) * w.1.2 (x.1.2/P)) * (w.2.1 (x.2.1/P) * w.2.2 (x.2.2/P))

lemma pair_sum {T M : Type} [Semiring M] (s : Finset T) (f g : T → M) :
    (∑ j ∈ s ×ˢ s, f j.1 * g j.2) = (∑ i ∈ s, f i)*(∑ i ∈ s, g i) := by
  rw [sum_product,sum_mul_sum]

lemma tensor_sum {M : Type} [Semiring M] (P : ℕ) (a b c d : ℕ → M) :
    (∑ j ∈ mesh P, (a j.1.1 * b j.1.2) * (c j.2.1 * d j.2.2)) =
    ((∑ i ∈ range (4*P+1), a i)*(∑ i ∈ range (4*P+1), b i)) *
    ((∑ i ∈ range (4*P+1), c i)*(∑ i ∈ range (4*P+1), d i)) := by
  rw [mesh,pair_sum _ (fun j : ℕ × ℕ => a j.1 * b j.2) (fun j : ℕ × ℕ => c j.1 * d j.2),
    pair_sum,pair_sum]

lemma cost {w : Weight} (h : Regular w) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ, 0 < P → ∑ j ∈ mesh P, ‖coefficient w P j‖ ≤ C := by
  obtain ⟨A,i,a⟩ := variation h.1.1
  obtain ⟨B,k,b⟩ := variation h.1.2
  obtain ⟨C,l,c⟩ := variation h.2.1
  obtain ⟨D,m,d⟩ := variation h.2.2
  refine ⟨A*B*(C*D),by positivity, fun P hp => ?_⟩
  simp only [coefficient,norm_mul]
  rw [tensor_sum P (fun j => ‖changeAt w.1.1 P j‖) (fun j => ‖changeAt w.1.2 P j‖)
    (fun j => ‖changeAt w.2.1 P j‖) (fun j => ‖changeAt w.2.2 P j‖)]
  exact mul_le_mul (mul_le_mul (a P hp) (b P hp) (by positivity) i.le)
    (mul_le_mul (c P hp) (d P hp) (by positivity) l.le) (by positivity) (by positivity)

lemma piece_size {F : Form} (h : (whole F).Size) {j} (hj : j ∈ mesh F.P) :
    (piece F j).Size := by
  refine ⟨h.big,h.fit,h.c,h.d,h.a,h.b,h.rhs,?_⟩
  simpa only [mesh,mem_product,mem_range,piece,Fits,Nat.succ_eq_add_one,Nat.succ_le_iff] using hj

lemma decompose (F : Form) (w : Weight) {x : Pt} (h : x ∈ (whole F).cube) :
    ∑ j ∈ mesh F.P, (if x ∈ (piece F j).cube then coefficient w F.P j else 0) =
      weight w F.P x := by
  simp only [whole,full_box,Quad.cube,mem_product] at h
  rw [weight,←expand w.1.1 h.1.1,←expand w.1.2 h.1.2,←expand w.2.1 h.2.1,←expand w.2.2 h.2.2,
    ←tensor_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Rect.cube,piece,mem_product,term,coefficient,ite_mul,mul_ite,zero_mul,mul_zero,ite_and]
  split_ifs <;> rfl

#print axioms decompose
#print axioms cost
end
end FourSelmer.Arc.Smooth

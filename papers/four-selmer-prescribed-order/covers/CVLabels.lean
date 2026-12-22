import CVSupports

/-! Multiplication of the two positive labels is symmetric difference
modulo an explicit square. Intersections between the W and Y supports
are allowed. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Pick
variable {n p N t : ℕ} {m : List ℕ} {d : Frame (n+1)} {A B : Finset ℕ}

def labelOf (m : List ℕ) (A : Finset ℕ) := modulus (primes m A)

lemma label_empty (m : List ℕ) : labelOf m ∅ = 1 := by
  simp [labelOf,primes,modulus]

lemma label_xor (nd : m.Nodup) (ha : A ⊆ range m.length) (hb : B ⊆ range m.length) :
    ∃ r : ℕ, labelOf m A * labelOf m B = labelOf m (xorSet A B) * r^2 := by
  unfold labelOf
  rw [prime_xor nd ha hb]
  exact ⟨_,prod_xor _ _⟩

lemma Aligned.labels (a : Aligned t p N m d) (nd : m.Nodup) (x y : Space d.a d.b) :
    let L := supportsOf t N m d
    (∃ r : ℕ, labelOf m (L x).1 * labelOf m (L y).1 = labelOf m (L (x+y)).1 * r^2) ∧
    (∃ r : ℕ, labelOf m (L x).2 * labelOf m (L y).2 = labelOf m (L (x+y)).2 * r^2) := by
  intro L
  dsimp only [L,supportsOf,Prod.fst_add,Prod.snd_add]
  constructor
  · rw [physical_xor]
    exact label_xor nd ((a.w_sub _).trans (filter_subset _ _))
      ((a.w_sub _).trans (filter_subset _ _))
  · rw [physical_xor,completed_xor (a.y_sub x.2) (a.y_sub y.2)]
    exact label_xor nd ((completed_ok (a.y_sub _)).1.trans (filter_subset _ _))
      ((completed_ok (a.y_sub _)).1.trans (filter_subset _ _))

@[simp] lemma physical_empty {b : ℕ} (H : Finset ℕ) (e : Fin b ↪o Fin (n+1)) :
    physical H e 0 = ∅ := by simp [physical]

lemma supportsOf_left (t N : ℕ) (m : List ℕ) (d : Frame (n+1)) (x : Bits (Fin d.a)) :
    (supportsOf t N m d (x,0)).2 = ∅ := by simp [supportsOf,completed]

lemma supportsOf_right (t N : ℕ) (m : List ℕ) (d : Frame (n+1)) (y : Bits (Fin d.b)) :
    (supportsOf t N m d (0,y)).1 = ∅ := by simp [supportsOf]

#print axioms Aligned.labels
#print axioms supportsOf_left
#print axioms supportsOf_right
end FourSelmer.Pick

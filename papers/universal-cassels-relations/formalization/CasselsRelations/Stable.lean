module

public import CasselsRelations.Adjustment

@[expose] public section

/-! Track the actual split factors and scalar spaces after adjoining
the new inert primes. All positions refer to a fixed indexing of the
split primes. No ordering by size is needed. -/
namespace CasselsRelations.Frame
open Primes Finset Classical Module LinearMap
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}

abbrev Column (n : ℕ) (I : Type) := Site n I → F
def matrixForm (L : Tail n I) : Column n I →ₗ[F] Dual F (Column n I) :=
  (rForm L).compl₁₂ (coords n I).symm.toLinearMap (coords n I).symm.toLinearMap

/-- Conditions on one actual parameter, independent of how it was obtained. -/
structure Aligned (o : Old I) (L : Tail n I) (q : Site n I → ℕ) (D : ℕ) : Prop where
  admissible : Admissible o D
  system : System o.M univ q
  split : ∀ p, p.Prime → (p ∣ D ∧ nb p 5 = 0 ↔ ∃ j, q j = p)
  roots : ∀ i, ∃ g, Root (q i) g
  matrix : ∀ g, (∀ i, Root (q i) (g i)) →
    Matrix.toBilin' (readMatrix q g D) = matrixForm L

private theorem occurs {J : Type} (f : J → ℕ) (s : Finset J)
    (h : ∀ j ∈ s, (f j).Prime) {p : ℕ} (pr : p.Prime) (dv : p ∣ ∏ j ∈ s, f j) :
    ∃ j ∈ s, f j = p := by
  by_contra! ne
  exact pr.coprime_iff_not_dvd.mp (Nat.Coprime.prod_right
    (fun j hj => (Nat.coprime_primes pr (h j hj)).mpr (ne j hj).symm)) dv

theorem stable (s : Seed o (request o L)) {b S} (h : Batch s.N b S) :
    Aligned o L s.q (s.extend S) := by
  refine ⟨s.extend_admissible h,s.pos.sys,?_,s.root,?_⟩
  · intro p pr
    constructor
    · rintro ⟨dv,bit⟩
      rw [Seed.extend,Seed.D,pr.dvd_mul,pr.dvd_mul] at dv
      rcases dv with (dv|dv)|dv
      · obtain ⟨j,_,eq⟩ := occurs s.q univ s.pos.sys.prime pr dv
        exact ⟨j,eq⟩
      · have eq := (Nat.prime_dvd_prime_iff_eq pr s.pr).mp dv
        exact False.elim (one_ne_zero (s.inert.symm.trans (eq ▸ bit)))
      · obtain ⟨l,hl,rfl⟩ := occurs id S (fun l hl => (h.fresh l hl).1) pr dv
        exact False.elim (one_ne_zero (((h.fresh l hl).inert s.high).symm.trans bit))
    · rintro ⟨j,rfl⟩
      obtain ⟨g,hg⟩ := s.root j
      exact ⟨dvd_mul_of_dvd_left (s.dvd j) _,nb_zero.mpr
        ⟨g,by simpa [Root,sq] using hg.symm⟩⟩
  · intro g hg
    rw [← show Matrix.toBilin' (readMatrix s.q g s.D) = matrixForm L from actual_matrix s g hg]
    congr 1
    ext i j
    simp only [readMatrix,Matrix.of_apply]
    split
    · exact (s.extend_diagonal h i (g i) (hg i)).trans (s.diagonal i (g i) (hg i)).symm
    · rfl

theorem aligned (s : Seed o (request o L)) : Aligned o L s.q s.D := by
  simpa [Seed.extend] using stable s (b := 0) (S := ∅) ⟨by simp,by simp; exact Nat.ModEq.refl 1⟩

theorem matrix_left (z : Column n I) :
    (∀ y, matrixForm L z y = 0) ↔ ∃ k : Vec n, z = embed L (0,k) := by
  obtain ⟨x,rfl⟩ := (coords n I).surjective z
  obtain ⟨⟨⟨v,k⟩,u⟩,rfl⟩ := (basisChange L).surjective x
  constructor
  · intro h
    have hk := (left_radical L ((v,k),u)).mp (fun y => by
      have a := h (coords n I y)
      simpa [matrixForm,rForm_apply] using a)
    obtain ⟨rfl,rfl⟩ : v = 0 ∧ u = 0 := hk
    exact ⟨k,rfl⟩
  · rintro ⟨k',eq⟩ y
    rw [eq]
    obtain ⟨b,rfl⟩ := (coords n I).surjective y
    simpa [matrixForm,embed,rForm_apply] using
      (left_radical L ((0,k'),0)).mpr ⟨rfl,rfl⟩ b

theorem matrix_right (z : Column n I) :
    (∀ y, matrixForm L y z = 0) ↔ ∃ v : Vec n, z = embed L (v,0) := by
  obtain ⟨x,rfl⟩ := (coords n I).surjective z
  obtain ⟨⟨⟨v,k⟩,u⟩,rfl⟩ := (basisChange L).surjective x
  constructor
  · intro h
    have hv := (right_radical L ((v,k),u)).mp (fun y => by
      have a := h (coords n I y)
      simpa [matrixForm,rForm_apply] using a)
    obtain ⟨rfl,rfl⟩ : k = 0 ∧ u = 0 := hv
    exact ⟨v,rfl⟩
  · rintro ⟨v',eq⟩ y
    rw [eq]
    obtain ⟨b,rfl⟩ := (coords n I).surjective y
    simpa [matrixForm,embed,rForm_apply] using
      (right_radical L ((v',0),0)).mpr ⟨rfl,rfl⟩ b

end
end CasselsRelations.Frame

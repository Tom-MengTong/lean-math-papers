module

public import CasselsRelations.Seed
public import CasselsRelations.Bridge

@[expose] public section
/-! Identify the split prime labels with the positions in the finite
construction. The actual residue matrix pulls back to the form rForm. -/
namespace CasselsRelations.Frame
open Primes Classical Module LinearMap
noncomputable section

abbrev Site (n : ℕ) (I : Type) := (Fin n ⊕ Fin n) ⊕ Added n I
abbrev Space (n : ℕ) (I : Type) := Positions n (Added n I)
variable {n r : ℕ} {I : Type}

def coords (n : ℕ) (I : Type) : Space n I ≃ₗ[F] (Site n I → F) where
  toFun x := Sum.elim (Sum.elim x.1.1 x.1.2) x.2
  invFun f := ((fun i => f (.inl (.inl i)),fun i => f (.inl (.inr i))),fun i => f (.inr i))
  left_inv _ := rfl
  right_inv f := by funext i; rcases i with (i|i)|i <;> rfl
  map_add' x y := by funext i; rcases i with (i|i)|i <;> rfl
  map_smul' c x := by funext i; rcases i with (i|i)|i <;> rfl

def eSite : Site n I → F := Sum.elim (fun _ => 1) (fun _ => 0)
def wSite (p : I) : Site n I → F :=
  Sum.elim (fun _ => 0) fun j => if j.1 = p then 1 else 0

def axis (i : Site n I) := (coords n I).symm (Pi.single i 1)

theorem axis_fst (i : Site n I) : (axis i).1 =
    (fun k => if Sum.inl (Sum.inl k) = i then 1 else 0,
     fun k => if Sum.inl (Sum.inr k) = i then 1 else 0) := by
  apply Prod.ext <;> funext k <;> exact Pi.single_apply _ _ _

theorem polar_axis (i j : Site n I) (ne : i ≠ j) :
    polar (axis i).1 (axis j).1 = eSite i * eSite j := by
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;>
    simp [axis_fst,polar,dot,mass,eSite] at ne ⊢ <;> exact Ne.symm ne

variable [Fintype I]

def request (o : Old I) (L : Tail n I) : Request I (Site n I) where
  e := eSite
  v p j := wSite p j + eps (o.p p) * eSite j
  R i j := rForm L (axis i) (axis j)
  law i j ne := by
    have h := (reciprocity L (axis i) (axis j)).trans (polar_axis i j ne)
    rw [rForm_apply,rForm_apply,← h,add_assoc,twice,add_zero]

def embed (L : Tail n I) : Pair n →ₗ[F] (Site n I → F) :=
  (coords n I).toLinearMap.comp
    ((basisChange L).toLinearMap.comp (inl F (Pair n) (Added n I → F)))

theorem embed_inj (L : Tail n I) : Function.Injective (embed L) :=
  (coords n I).injective.comp ((basisChange L).injective.comp inl_injective)

variable {o : Old I} {L : Tail n I}

theorem actual_eps (s : Seed o (request o L)) (j : Site n I) :
    eps (s.q j) = eSite j := (mod40_prop (s.pos.cls j (Finset.mem_univ _))).2.1

theorem actual_bar (s : Seed o (request o L)) (p : I) (j : Site n I) :
    nb (s.q j) (o.p p) = wSite p j := by
  have old := o.sys.prime p (Finset.mem_univ _)
  have co := s.pos.sys.cop j (Finset.mem_univ _)
  have ne : o.p p ≠ s.q j := fun h =>
    (s.prime j).coprime_iff_not_dvd.mp co (h ▸ o.old_dvd p)
  rw [Primes.reciprocity old (s.prime j) (o.sys.odd p (Finset.mem_univ _))
    (by have := s.gt j; omega) ne,actual_eps,s.pos.old j (Finset.mem_univ _) p]
  change _ + (wSite p j + _) = _
  rw [add_left_comm,twice,add_zero]

/-- Matrix from Section 2 with either residue root at every position. -/
def readMatrix {J : Type} (q g : J → ℕ) (D : ℕ) : Matrix J J F :=
  Matrix.of fun i j => if i = j then nb (q i) (diag D (q i) (g i)) else nb (q i) (q j)

theorem actual_matrix (s : Seed o (request o L)) (g : Site n I → ℕ)
    (hg : ∀ j, Root (s.q j) (g j)) :
    Matrix.toBilin' (readMatrix s.q g s.D) =
      (rForm L).compl₁₂ (coords n I).symm.toLinearMap (coords n I).symm.toLinearMap := by
  apply (Pi.basisFun F (Site n I)).ext
  intro i
  apply (Pi.basisFun F (Site n I)).ext
  intro j
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single,readMatrix,Matrix.of_apply]
  change _ = (request o L).R i j
  split
  · subst j; exact s.diagonal i (g i) (hg i)
  · exact s.pos.off i (Finset.mem_univ _) j (Finset.mem_univ _) ‹_›

/-- Every set of three coefficient tables has a prepared frame and infinitely
many actual seed parameters. The isogeny-pairing values are not adjusted yet. -/
theorem prepare_seeds (o : Old I) (le : r ≤ n) (ev : Even (n-r))
    (C : I → Upper n) (P : I → Rectangle n r) (E : I → Upper r) :
    ∃ (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (G : Alt n), Prepared a L G ∧
      kk L = C ∧ (∀ t, kh a L t = P ∧ hh a L t = E) ∧
      Set.Infinite {D | ∃ s : Seed o (request o L), D = s.D ∧ Admissible o D} := by
  obtain ⟨a,L,G,h,hc,hpe⟩ := prepare le ev C P E
  exact ⟨a,L,G,h,hc,hpe,unbounded_seeds o _⟩

end
end CasselsRelations.Frame

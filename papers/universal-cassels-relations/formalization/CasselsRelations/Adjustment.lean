module

public import CasselsRelations.Variation

@[expose] public section

/-! Simultaneous control of the two local variation sums in Lemma 4.1.
No relation between those sums and an actual isogeny pairing is assumed
until the separate arithmetic interface. -/
namespace CasselsRelations.Frame
open Primes Module LinearMap
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I}

theorem sym_part (A : Alt n) (x y : Vec n) :
    part (entry n A) x y + part (entry n A) y x = A.val x y := by
  let Q := part (entry n A)
  let B : Alt n := ⟨Q + Q.flip,fun z => twice (Q z z)⟩
  have h : B = A := by
    apply entry_injective
    funext ⟨j,i⟩
    exact part_eval _ j i
  exact congrArg (fun T : Alt n => T.val x y) h

/-- On the two summands prescribe the two separate increments, with
zero cross term. The same alternating form realizes both. -/
def joint (B C : Alt n) : Pair n →ₗ[F] Dual F (Pair n) :=
  let a := fst F (Vec n) (Vec n)
  let k := snd F (Vec n) (Vec n)
  (part (entry n B)).compl₁₂ a a + (part (entry n C)).compl₁₂ k k

theorem joint_eval (B C : Alt n) (x y : Pair n) :
    joint B C x y + joint B C y x = B.val x.1 y.1 + C.val x.2 y.2 := by
  change (part (entry n B) x.1 y.1 + part (entry n C) x.2 y.2) +
    (part (entry n B) y.1 x.1 + part (entry n C) y.2 x.2) = _
  rw [add_add_add_comm,sym_part,sym_part]

variable (s : Seed o (request o L))

/-- The product test allows arbitrary lifts by five and signs. Its conclusion
is stronger than disjointness of the two scalar images modulo five. -/
theorem separated {x y : Pair n} {a c a' c' : F}
    (sq : IsSquare ((scalar s.q a c (embed L x) * scalar s.q a' c' (embed L y) : ℤ) : ℚ)) :
    x = y := embed_inj L (s.separate sq).2

theorem scalar_disjoint {x y : Vec n} {a c a' c' : F}
    (sq : IsSquare ((scalar s.q a c (embed L (x,0)) *
      scalar s.q a' c' (embed L (0,y)) : ℤ) : ℚ)) : x = 0 ∧ y = 0 := by
  have h := separated s sq
  exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩

/-- The variation is measured on the actual integer representatives in
the two pure summands. Allow any choices of sign and lift on either side. -/
def Moves (S : Finset ℕ) (A₀ K₀ A K : Alt n) : Prop :=
  ∀ (x y : Vec n) (a c a' c' : F),
    (A₀.val x y + change S (scalar s.q a c (embed L (x,0)))
      (scalar s.q a' c' (embed L (y,0))) = A.val x y) ∧
    (K₀.val x y + change S (scalar s.q a c (embed L (0,x)))
      (scalar s.q a' c' (embed L (0,y))) = K.val x y)

theorem adjust (b : ℕ) (A₀ K₀ A K : Alt n) :
    ∃ S, Batch s.N b S ∧ S.Nonempty ∧ Moves s S A₀ K₀ A K := by
  obtain ⟨S,h,ne,eff⟩ := symmetrize s (embed L) (embed_inj L) b (joint (A₀ + A) (K₀ + K))
  refine ⟨S,h,ne,?_⟩
  intro x y a c a' c'
  constructor
  · rw [eff]
    change A₀.val x y + (joint (A₀ + A) (K₀ + K) (x,0) (y,0) +
      joint (A₀ + A) (K₀ + K) (y,0) (x,0)) = _
    rw [joint_eval]
    simp [← add_assoc,twice]
  · rw [eff]
    change K₀.val x y + (joint (A₀ + A) (K₀ + K) (0,x) (0,y) +
      joint (A₀ + A) (K₀ + K) (0,y) (0,x)) = _
    rw [joint_eval]
    simp [← add_assoc,twice]

theorem infinite_adjustments (A₀ K₀ A K : Alt n) :
    Set.Infinite {D | Admissible o D ∧ ∃ S, D = s.extend S ∧ Batch s.N 0 S ∧
      Moves s S A₀ K₀ A K} := by
  rw [Set.infinite_iff_exists_gt]
  intro b
  obtain ⟨S,h,ne,eff⟩ := adjust s b A₀ K₀ A K
  refine ⟨s.extend S, ⟨s.extend_admissible h,S,rfl,⟨?_,h.fixed⟩,eff⟩,s.extend_large h ne⟩
  intro l hl
  have f := h.fresh l hl
  exact ⟨f.1,f.2.1,f.1.pos,f.2.2.2⟩

end
end CasselsRelations.Frame

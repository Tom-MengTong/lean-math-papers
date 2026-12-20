module

public import CasselsRelations.Frame
public import CasselsRelations.Rows

@[expose] public section

/-! Simultaneously encoding the three prescribed blocks for each old prime
in disjoint added positions. We use one triple per basis vector of the
direct sum. The number of extra positions does not depend on the weights. -/
namespace CasselsRelations.Frame
noncomputable section
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]

abbrev Extra (V : Type) [AddCommGroup V] [Module F V] :=
  Fin (finrank F V) × Fin 3

def triples (Q : V →ₗ[F] Dual F V) : V →ₗ[F] (Extra V → F) :=
  let b := Module.finBasis F V
  LinearMap.pi fun (i,j) => if j = 0 then b.coord i else
    if j = 1 then Q (b i) else b.coord i + Q (b i)

theorem zero_sum (Q : V →ₗ[F] Dual F V) (x : V) :
    ∑ i, triples Q x i = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  rw [Fin.sum_univ_three]
  simp [triples, twice]

private theorem decompose (Q : V →ₗ[F] Dual F V) (x y : V) :
    let b := Module.finBasis F V
    (∑ i, b.coord i x * Q (b i) y) = Q x y := by
  let b := Module.finBasis F V
  have eq := congrArg (fun z => Q z y) (b.sum_repr x)
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at eq
  exact eq

theorem diagonal (Q : V →ₗ[F] Dual F V) (x y : V) :
    dot (triples Q x) (triples Q y) = Q x y + Q y x := by
  unfold dot
  rw [Fintype.sum_prod_type, ← decompose Q x y, ← decompose Q y x, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  let b := Module.finBasis F V
  change b.coord i x * b.coord i y + Q (b i) x * Q (b i) y +
    (b.coord i x + Q (b i) x) * (b.coord i y + Q (b i) y) = _
  rw [triple, mul_comm (Q (b i) x)]

variable {n r : ℕ}
def unitVec {n : ℕ} (i : Fin n) : Vec n := Pi.single i 1

def mixed (p : Rectangle n r) : Mix n r :=
  Matrix.toLinearMap₂' F (Matrix.of fun i j => p (i,j))

def part (z : Upper n) : Mix n n := Matrix.toBilin' (upper z)

theorem part_eval (z : Upper n) (j : Fin n) (i : Fin j.val) :
    let e := unitVec (i.castLT (i.isLt.trans j.isLt))
    let f := unitVec j
    part z e f + part z f e = z ⟨j,i⟩ := by
  have lt : (i.castLT (i.isLt.trans j.isLt)).val < j.val := i.isLt
  simp only [unitVec, part, Matrix.toBilin'_single, upper, Matrix.of_apply,
    dite_eq_left lt, dite_eq_right (not_lt_of_ge lt.le), add_zero]
  rfl

/-- The first coordinate belongs to the primary space A and the second to K.
b retracts A to H. -/
def pack (b : Vec n →ₗ[F] Vec r) (c : Upper n) (p : Rectangle n r) (e : Upper r) :
    Pair n →ₗ[F] Dual F (Pair n) :=
  let k := snd F (Vec n) (Vec n)
  let h := b.comp (fst F (Vec n) (Vec n))
  (part c).compl₁₂ k k + (mixed p).compl₁₂ k h + (part e).compl₁₂ h h

theorem pack_eval (b : Vec n →ₗ[F] Vec r) (c : Upper n) (p : Rectangle n r) (e : Upper r)
    (x y : Pair n) :
    pack b c p e x y = part c x.2 y.2 + mixed p x.2 (b y.1) + part e (b x.1) (b y.1) := rfl

variable {I : Type}
def attach (b : Vec n →ₗ[F] Vec r) (C : I → Upper n) (P : I → Rectangle n r)
    (E : I → Upper r) : Pair n →ₗ[F] (I × Extra (Pair n) → F) :=
  LinearMap.pi fun (p,i) => (LinearMap.proj i).comp (triples (pack b (C p) (P p) (E p)))

def slice (L : Pair n →ₗ[F] (I × Extra (Pair n) → F)) (p : I) (x : Pair n) :=
  fun i => L x (p,i)

/-- One and the same appended matrix gives all diagonal and mixed blocks.
Basis vectors suffice because all expressions are bilinear. -/
theorem prescribed_slices (a : Vec r →ₗ[F] Vec n) (ha : Function.Injective a)
    (C : I → Upper n) (P : I → Rectangle n r) (E : I → Upper r) :
    ∃ L : Pair n →ₗ[F] (I × Extra (Pair n) → F), ∀ p : I,
      (∀ x, ∑ i, slice L p x i = 0) ∧
      (∀ (j : Fin n) (i : Fin j.val),
        dot (slice L p (0,unitVec (i.castLT (i.isLt.trans j.isLt))))
          (slice L p (0,unitVec j)) = C p ⟨j,i⟩) ∧
      (∀ i j, dot (slice L p (0,unitVec i))
          (slice L p (a (unitVec j),0)) = P p (i,j)) ∧
      (∀ (j : Fin r) (i : Fin j.val),
        dot (slice L p (a (unitVec (i.castLT (i.isLt.trans j.isLt))),0))
          (slice L p (a (unitVec j),0)) = E p ⟨j,i⟩) := by
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective (ker_eq_bot.mpr ha)
  have left (x) : b (a x) = x := DFunLike.congr_fun hb x
  refine ⟨attach b C P E, fun p => ?_⟩
  have sl (x) : slice (attach b C P E) p x =
      triples (pack b (C p) (P p) (E p)) x := rfl
  simp only [sl, zero_sum, diagonal, pack_eval, left, map_zero, LinearMap.zero_apply,
    add_zero, zero_add]
  refine ⟨fun _ => trivial, part_eval _,?_,part_eval _⟩
  intro i j
  simp [mixed, unitVec, Matrix.toLinearMap₂'_apply, Pi.single_apply]

end
end CasselsRelations.Frame

module

public import CasselsRelations.Positions
public import CasselsRelations.Radicals
public import CasselsRelations.Simultaneous

@[expose] public section

/-! A finite construction for the three *coefficient tables* in Proposition 4.2.
The last theorem isolates the remaining hypothesis about arithmetic realization.
No twists or local Kummer maps are constructed in this file. -/
namespace CasselsRelations.Frame
open LinearMap Module
noncomputable section

abbrev Added (n : ℕ) (I : Type) := I × Extra (Pair n)
abbrev Tail (n : ℕ) (I : Type) := Pair n →ₗ[F] (Added n I → F)

variable {n r : ℕ} {I : Type}

/-- On the embedded columns, the row w is supported on the added positions
for p. The sign bit t switches between w and v = w + t ε. -/
def wEval (L : Tail n I) (p : I) (x : Pair n) : F := ∑ i, slice L p x i
def epsEval (x : Pair n) : F := mass ((leading n x).1 + (leading n x).2)
def vEval (L : Tail n I) (p : I) (t : F) (x : Pair n) : F :=
  wEval L p x + t * epsEval x

def diagOld (x y : Pair n) : F :=
  dot (leading n x).1 (leading n y).1 + dot (leading n x).2 (leading n y).2

def pullG (L : Tail n I) (p : I) (t : F) (x y : Pair n) : F :=
  dot (slice L p x) (slice L p y) + t * diagOld x y + vEval L p t x * vEval L p t y

def kk (L : Tail n I) (p : I) : Upper n := fun ⟨j,i⟩ =>
  pullG L p 0 (0,unitVec (i.castLT (i.isLt.trans j.isLt))) (0,unitVec j)

def kh (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (t : I → F) (p : I) :
    Rectangle n r := fun ⟨i,j⟩ =>
  let x : Pair n := (0,unitVec i)
  let y : Pair n := (a (unitVec j),0)
  dot (slice L p x) (slice L p y) + wEval L p x * vEval L p (t p) y

def hh (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (t : I → F) (p : I) :
    Upper r := fun ⟨j,i⟩ =>
  pullG L p (t p) (a (unitVec (i.castLT (i.isLt.trans j.isLt))),0) (a (unitVec j),0)

theorem pure_pullback (L : Tail n I) (p : I) (t : F) (x y : Vec n)
    (hz : ∀ z, wEval L p z = 0) :
    pullG L p t (x,0) (y,0) = dot (slice L p (x,0)) (slice L p (y,0)) := by
  have iso : diagOld (x,0) (y,0) + epsEval (x,0) * epsEval (y,0) = 0 := by
    change polar (leading n (x,0)) (leading n (y,0)) = 0
    rw [polar_leading]
    simp [dot]
  simp only [pullG,vEval,hz,zero_add]
  exact correction _ _ _ _ _ iso

/-- One frame works simultaneously for all p, even with arbitrary sign bits. -/
theorem finite_tables (a : Vec r →ₗ[F] Vec n) (ha : Function.Injective a)
    (C : I → Upper n) (P : I → Rectangle n r) (E : I → Upper r) :
    ∃ L : Tail n I, (∀ p x, wEval L p x = 0) ∧ kk L = C ∧
      ∀ t, kh a L t = P ∧ hh a L t = E := by
  obtain ⟨L,h⟩ := prescribed_slices a ha C P E
  have z (p : I) : ∀ x, wEval L p x = 0 := (h p).1
  refine ⟨L,z,?_,fun t => ⟨?_,?_⟩⟩
  · funext p ⟨j,i⟩
    simp only [kk,pullG,vEval,z,zero_mul,add_zero]
    exact (h p).2.1 j i
  · funext p ⟨i,j⟩
    simp only [kh,z,zero_mul,add_zero]
    exact (h p).2.2.1 i j
  · funext p ⟨j,i⟩
    simp only [hh,pure_pullback L p (t p) _ _ (z p)]
    exact (h p).2.2.2 j i

theorem position_count [Fintype I] (n : ℕ) :
    2*n + Fintype.card (Added n I) = 2*n + Fintype.card I * (6*n) := by
  simp only [Added,Extra,Pair,Vec,Fintype.card_prod,Fintype.card_fin,finrank_prod,
    finrank_pi]
  ring

variable {U : Type} [AddCommGroup U] [Module F U] [Fintype I]
variable {A : Flag U} {T : Family U}

/-- Finite conditions for a fixed frame. Disjointness here is in the space
of split positions. Identifying it with disjointness in W_* needs arithmetic. -/
structure Prepared (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (G : Alt n) : Prop where
  injective : Function.Injective a
  radical : ker G.val = range a
  balanced : ∀ p x, wEval L p x = 0
  reciprocal : ∀ x y, rForm L x y + rForm L y x = polar x.1 y.1
  separate : Disjoint (ker (rForm L)) (ker (rForm L).flip)
  left : ∀ x, (∀ y, rForm L (basisChange L x) y = 0) ↔ x.1.1 = 0 ∧ x.2 = 0
  right : ∀ x, (∀ y, rForm L y (basisChange L x) = 0) ↔ x.1.2 = 0 ∧ x.2 = 0

theorem prepare (le : r ≤ n) (ev : Even (n-r))
    (C : I → Upper n) (P : I → Rectangle n r) (E : I → Upper r) :
    ∃ (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (G : Alt n), Prepared a L G ∧
      kk L = C ∧ ∀ t, kh a L t = P ∧ hh a L t = E := by
  obtain ⟨a,ha⟩ := embed_of_dim (U := Vec r) (V := Vec n) (by simpa [Vec] using le)
  obtain ⟨G,hG⟩ := prescribed_radical a ha ev
  obtain ⟨L,hz,hc,h⟩ := finite_tables a ha C P E
  exact ⟨a,L,G,⟨ha,hG,hz,reciprocity L,disjoint L,left_radical L,right_radical L⟩,hc,h⟩

/-- For a prepared frame and reference block, the missing arithmetic input
is an infinite supply of actual twists with the three restriction formulas.
The abstract predicate T must be instantiated with the arithmetic family. -/
def ArithmeticInput (B : Rows A I) (t : I → F) (T : Family U) : Prop :=
  ∀ (n r : ℕ), r ≤ n → Even (n-r) →
    ∀ (a : Vec r →ₗ[F] Vec n) (L : Tail n I) (G : Alt n), Prepared a L G →
    ∀ base : Upper n,
    Set.Infinite {D | ∃ S, T n r D S ∧ (S B.ref).1 = base ∧
      (∀ u : ker B.parity, (S u.val).1 = ∑ p, B.m u p • kk L p) ∧
      (∀ u : A.J, (S u.val).2.1 = ∑ p, B.h u p • kh a L t p) ∧
      (∀ u : A.J₀, (S u.val).2.2 = ∑ p, B.w u p • hh a L t p)}

theorem row_supply (B : Rows A I) (t : I → F) (arith : ArithmeticInput B t T) :
    RowSupply B T := by
  intro n r le ev C P E base
  obtain ⟨a,L,G,ready,hc,rest⟩ := prepare le ev C P E
  obtain ⟨hp,he⟩ := rest t
  simpa only [hc,hp,he] using arith n r le ev a L G ready base

theorem realization (B : Rows A I) (t : I → F) (arith : ArithmeticInput B t T) :
    Realization A T := realization_of_rows B (row_supply B t arith)

end
end CasselsRelations.Frame

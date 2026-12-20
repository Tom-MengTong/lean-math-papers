module

public import CasselsArithmetic.Ordinary

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

/-- A witnessed lower bound inside the actual ordinary Selmer quotient. -/
def Lower (r : Row) (D n : ℕ) : Prop :=
  ∃ h : Good r D,
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∀ τ : Places, ∃ l : Vec n →+
      Ordinary (W := Xcurve r D) τ (T := rationalT r D) h.only_two.2 2 rfl,
      Function.Injective l

/-- Fix the whole progression and the requested dimension. The *same*
infinitely many twists work simultaneously for every certified row whose
old primes are covered. No pairing or variation law is an input. -/
theorem many_lower {I : Type} [Fintype I] (o : Old I) (n : ℕ) :
    Set.Infinite {D | Admissible o D ∧
      ∀ r : Row, Certified r o.d → covered o r → Lower r D n} := by
  let L : Tail n I := 0
  apply (unbounded_seeds o (request o L)).mono
  rintro D ⟨s,rfl,hD⟩
  refine ⟨hD,fun r c e => ?_⟩
  have h := good_certified c hD.1
  exact ⟨h,fun τ => h.ordinary_lower τ c (aligned s) e⟩

/-- One small simultaneous example. The second row has N = 101
and W = −19. Both are included in the progression modulus. -/
def exampleClass : Old Bool where
  p := fun i => if i then 101 else 19
  sys := by
    constructor
    · intro i _;cases i <;> decide
    · intro i _;cases i <;> decide
    · intro i _;cases i <;> decide
    · intro i _ j _;cases i <;> cases j <;> decide
  d := 53
  class40 := by decide
  unit := by decide

def firstRow : Row := ⟨1,0,[],[]⟩
def secondRow : Row := ⟨1,2,[101],[19]⟩

theorem example_lower (n : ℕ) :
    Set.Infinite {D : ℕ | 0 < D ∧ Squarefree D ∧ D ≡ 53 [MOD 76760] ∧
      Lower firstRow D n ∧ Lower secondRow D n} := by
  have m : exampleClass.M = 76760 := by decide
  apply (many_lower exampleClass n).mono
  rintro D ⟨⟨pos,sf,eq⟩,all⟩
  rw [m] at eq
  refine ⟨pos,sf,eq,all firstRow (Row.certified (by decide)) ?_,
    all secondRow (Row.certified (by decide)) ?_⟩
  · intro p _ dv
    rw [m]
    have e : p ∣ 1 := dv.elim id id
    exact dvd_trans e (one_dvd _)
  · intro p _ dv
    rw [m]
    rcases dv with e|e
    · exact dvd_trans (show p ∣ 19 from e) (by decide)
    · exact dvd_trans (show p ∣ 101 from e) (by decide)

end
end CasselsRelations.Arith

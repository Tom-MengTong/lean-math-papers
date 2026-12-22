import CurveSize
import ActualSlots
import MatrixFamily

/-! The row as a function of the two *integers* p and d. All orderings
of a tuple therefore feed a single statistic. The dummy case is unreachable
on the entire sample, even on rows rejected by the greedy cut. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open IsDedekindDomain
namespace FourSelmer.Pick
variable {l k : ℤ} {p d : ℕ} {ν : Bool}

def leftShift (ν : Bool) (l : ℤ) (p : ℕ) : ℚ :=
  if ν then -((l:ℚ)*p) else (l:ℚ)*p
def rightShift (ν : Bool) (l k : ℤ) (p : ℕ) : ℚ :=
  if ν then affineValue l k p else -(affineValue l k p:ℚ)
abbrev model (ν : Bool) (l k : ℤ) (p d : ℕ) :=
  Family.curve (d:ℚ) (leftShift ν l p) (rightShift ν l k p)

lemma left_cases (ν : Bool) (l : ℤ) (p : ℕ) :
    leftShift ν l p = ↑(l.natAbs*p) ∨ leftShift ν l p = -(↑(l.natAbs*p):ℚ) := by
  have h : (l:ℚ) = l.natAbs ∨ (l:ℚ) = -(l.natAbs:ℚ) := by
    rcases le_total 0 l with h|h
    · left
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) (Int.eq_natAbs_of_nonneg h)
    · right
      simpa only [Int.cast_natCast,Int.cast_neg] using
        congrArg (fun z : ℤ => (z:ℚ)) (Int.eq_neg_natAbs_of_nonpos h)
  unfold leftShift
  rw [Nat.cast_mul]
  rcases h with e|e <;> rw [e] <;> cases ν <;> simp only [Bool.false_eq_true,ite_false,
    ite_true,neg_mul,neg_neg,true_or,or_true]

lemma right_cases (ν : Bool) (l k : ℤ) (p : ℕ) :
    rightShift ν l k p = affineValue l k p ∨
      rightShift ν l k p = -(affineValue l k p:ℚ) := by
  cases ν <;> simp [rightShift]

lemma RowSize.sum (r : RowSize l k p d) (ν : Bool) :
    leftShift ν l p + rightShift ν l k p ≠ 0 := by
  have he : (affineValue l k p:ℚ) = l*(p:ℚ)+k := by
    exact_mod_cast (show (affineValue l k p:ℤ) = l*(p:ℤ)+k from Int.toNat_of_nonneg r.pos.le)
  have hk : (k:ℚ) ≠ 0 := by exact_mod_cast r.k0
  cases ν <;> simp only [leftShift,rightShift,Bool.false_eq_true,ite_false,ite_true,he] <;>
    exact fun e => hk (by linarith)

lemma RowSize.nonsingular (r : RowSize l k p d) (ν : Bool) :
    (model ν l k p d).IsElliptic := by
  have hl : l.natAbs ≠ 0 := fun e => r.lp (e.symm ▸ dvd_zero _)
  have hl' : l ≠ 0 := fun h => hl (by rw [h]; rfl)
  refine Family.elliptic (by exact_mod_cast r.nonzero) ?_ ?_ (r.sum ν)
  · rcases left_cases ν l p with h|h <;> simp [h,hl',r.prime.ne_zero]
  · rcases right_cases ν l k p with h|h <;> simp [h,r.free.ne_zero]


/-- Bundling the field family keeps proofs independent of the
presentation of the completions. The real place is always imposed. -/
structure Places where
  ι : Type
  L : ι → Type
  [fields : ∀ i, Field (L i)]
  [algebras : ∀ i, Algebra ℚ (L i)]
  fin : ∀ i, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (L i)
  inf : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ

attribute [instance] Places.fields Places.algebras

abbrev QFinPlaces := (v : HeightOneSpectrum ℤ) →
  SeparableClosure ℚ →ₐ[ℚ] SeparableClosure (v.adicCompletion ℚ)
abbrev QRealPlace := SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ

def rational (τ : QFinPlaces) (σ : QRealPlace) : Places where
  ι := HeightOneSpectrum ℤ
  L v := v.adicCompletion ℚ
  fin := τ
  inf := σ

def realRow (V : Places) (ν : Bool) (l k : ℤ) (p d : ℕ) : Sample.Row :=
  let W := model ν l k p d
  if _ : W.IsElliptic then
    Tier.sampleRow W V.fin (fun _ : Unit => V.inf)
  else
    { S₂ := Unit
      S₄ := ZMod 1
      Sha := ZMod 1
      exponent := fun _ => Subsingleton.elim _ _
      rank := 0 }

lemma RowSize.shifts (s : RowSize l k p d) (ν : Bool) :
    (d:ℚ) ≠ 0 ∧ leftShift ν l p ≠ 0 ∧ rightShift ν l k p ≠ 0 := by
  have hl : l.natAbs ≠ 0 := fun e => s.lp (e.symm ▸ dvd_zero _)
  have hl' : l ≠ 0 := fun h => hl (by rw [h]; rfl)
  refine ⟨by exact_mod_cast s.nonzero,?_,?_⟩
  · rcases left_cases ν l p with h|h <;> simp [h,hl',s.prime.ne_zero]
  · rcases right_cases ν l k p with h|h <;> simp [h,s.free.ne_zero]

theorem RowSize.image (s : RowSize l k p d) (ν : Bool) {R : Type} [AddCommGroup R]
    (f : (model ν l k p d).toAffine.Point →+ R) (hf : ∀ x, f x = 0 ↔ ∃ y, (2:ℕ) • y = x) :
    Nat.card (f '' {t | (2:ℕ) • t = 0}) = 4 := by
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := Family.triangular s.prime s.p2 s.nonzero s.small s.smallN
    s.free s.odd s.lp s.np (left_cases ν l p) (right_cases ν l k p)
  let : Fact p.Prime := ⟨s.prime⟩
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨hd,hP,hM⟩ := s.shifts ν
  exact Family.image_count f hf hd hP hM (s.sum ν) (p:=p) (s:=r)
    (by rw [h₁]; decide) (by rw [h₂]; decide) (by rw [h₃]; decide)

#print axioms RowSize.nonsingular
#print axioms RowSize.image
#print axioms rational
#print axioms realRow
end FourSelmer.Pick

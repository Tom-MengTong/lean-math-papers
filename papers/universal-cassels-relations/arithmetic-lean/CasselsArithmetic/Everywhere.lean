module

public import CasselsArithmetic.Quartic
public import CasselsArithmetic.Twelve
public import CasselsArithmetic.OldPoints
public import CasselsArithmetic.Infinity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

/-- All completions, with no local subgroup supplied as a hypothesis. -/
def everywhere (a b : ℚ) [(model a b).IsElliptic] (z : ℤ) : Prop :=
  hit a b (z:ℝ) ∧ ∀ (p : ℕ) [Fact p.Prime], hit a b (z:ℚ_[p])

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

/-- The two marked projections on the normalized representatives of Section 2.
There is no nonsplit place left to test separately. -/
theorem everywhere_coordinates (h : Good r D) (c : Certified r o.d) (s : Aligned o L f D)
    (e : covered o r) (w : Column n I) (a : F) :
    let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
    let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
    (everywhere (-2*coeffA r D) (coeffT r D) (scalar f a 0 w) ↔
      a = 0 ∧ ∃! v : Vec n, w = embed L (v,0)) ∧
    (everywhere (coeffA r D) (coeffB r D) (scalar f a 0 w) ↔
      a = dot (eps ∘ f) w ∧ ∃! k : Vec n, w = embed L (0,k)) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  obtain ⟨u,t⟩ := from_aligned s
  let z := scalar f a 0 w
  have nz : z ≠ 0 := mul_ne_zero (by unfold sign;split <;>norm_num)
    (Int.natCast_ne_zero.mpr (t.magnitude w).ne')
  have n2 : (z:ℚ_[2]) ≠ 0 := by exact_mod_cast nz
  have eq := (s.admissible.2.2.of_dvd o.dvd).trans o.class40
  have inf := at_infinity h (by exact_mod_cast nz : (z:ℝ) ≠ 0)
  have dy := source_two (r := r) c eq n2 (by unfold z;rw [t.four];exact sign_cases _)
  have two := target_two c eq n2 (t.all_target w a)
  have old (p : ℕ) [Fact p.Prime] (out : ∀ j, p ≠ f j) (np : p ≠ 2) :
      hit (coeffA r D) (coeffB r D) (z:ℚ_[p]) ∧
      hit (-2*coeffA r D) (coeffT r D) (z:ℚ_[p]) := by
    by_cases five : p = 5
    · subst p
      have m : (z:ℚ_[5]) ≠ 0 := by exact_mod_cast nz
      exact ⟨hit_square m (t.at_five w a), hit_square m (t.at_five w a)⟩
    have p2 := (Fact.out : p.Prime).two_le
    have y := odd_hits h c s e (show 2 < p by omega) five out (t.off_support w a out)
    rw [PadicInt.coe_intCast] at y
    exact y
  obtain ⟨T,S⟩ := full_coordinates h s e w a
  simp only [localConditions,ite_true,one_ne_zero,ite_false,splitImage,represented] at T S
  constructor
  · rw [← T]
    constructor
    · rintro ⟨i,fj⟩
      exact ⟨⟨inf.1.mp i,t.all_target w a⟩,t.at_five w a,fun _ _ => t.off_support w a,
        fun j _ => fj (f j)⟩
    · rintro ⟨⟨i,_⟩,_,_,sp⟩
      refine ⟨inf.1.mpr i,?_⟩
      intro p inst
      by_cases j : ∃ j, p = f j
      · obtain ⟨j,rfl⟩ := j
        exact sp j
      push Not at j
      by_cases y : p = 2
      · subst p; exact two
      exact (old p j y).2
  · rw [← S]
    constructor
    · rintro ⟨_,fj⟩
      exact ⟨dy.mp (fj 2),t.at_five w a,fun _ _ => t.off_support w a,fun j _ => fj (f j)⟩
    · rintro ⟨i,_,_,sp⟩
      refine ⟨inf.2,?_⟩
      intro p inst
      by_cases j : ∃ j, p = f j
      · obtain ⟨j,rfl⟩ := j
        exact sp j
      push Not at j
      by_cases y : p = 2
      · subst p;exact dy.mpr i
      exact (old p j y).1

end
end CasselsRelations.Arith

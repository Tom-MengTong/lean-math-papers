module

public import CasselsRelations.Separation
public import Mathlib.Tactic.LinearCombination
public import CasselsRelations.List42
public import CasselsRelations.List76

@[expose] public section

/-! Direct square witnesses for the full lists. The middle product is checked
over any field with a specified square root of five, in particular Q(√5).
No class group or orientation lemma is required. -/
namespace CasselsRelations
variable {L : Type*} [Field L]

def zval (g : L) (z : ℤ × ℤ) : L := z.1 + g * z.2

def Oriented (g : L) (rs : List Row) (s : Finset (Index rs)) : Prop :=
  EvenNorm rs s ∧ IsSquare (∏ i ∈ s, zval g ((rs.get i).A,(rs.get i).B))

def Final (g : L) (rs : List Row) (s : Finset (Index rs)) : Prop :=
  Oriented g rs s ∧ IsSquare (∏ i ∈ s, ((rs.get i).W.natAbs : ℚ))

theorem zprod_eval (g : L) (hg : g*g = 5) (rs : List Row) :
    zval g (zprod rs) = (rs.map fun r => zval g (r.A,r.B)).prod := by
  induction rs with
  | nil => simp [zprod,zval]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, ← ih, zprod]
    simp only [zval, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((r.B : L) * ((zprod rs).2 : L)) * hg

theorem prod_index {M : Type*} [CommMonoid M] (rs : List Row) (f : Row → M) :
    (∏ i : Index rs, f (rs.get i)) = (rs.map f).prod := by
  rw [← Fin.prod_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem full {rs : List Row} {u v w t : ℤ} (len : Even rs.length)
    (check : squares rs u v w t) (g : L) (hg : g*g = 5) :
    Final g rs Finset.univ := by
  simp only [squares, Bool.and_eq_true, beq_iff_eq] at check
  obtain ⟨⟨hN,hZ⟩,hW⟩ := check
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa [Index] using len
  · refine ⟨(u : ℚ), ?_⟩
    rw [← Int.cast_prod, prod_index rs Row.N, hN, Int.cast_mul]
  · refine ⟨(v:L) + g * (w:L), ?_⟩
    rw [prod_index rs (fun r => zval g (r.A,r.B)), ← zprod_eval g hg, hZ]
    simp only [zval, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination -((w:L)^2) * hg
  · refine ⟨(t.natAbs : ℚ), ?_⟩
    rw [← Nat.cast_prod, prod_index rs (fun r => r.W.natAbs), hW, Int.natAbs_mul,
      Nat.cast_mul]

/-- The sets are ordered by the actual list positions, not by an unverified matrix. -/
structure Certificate (rs : List Row) (d : ℕ) : Prop where
  mod40 : d % 40 = 13
  parameters : ∀ r ∈ rs, Certified r d
  distinct : (rs.map Row.bad).Nodup
  norm : ∀ s : Finset (Index rs), EvenNorm rs s ↔ s = ∅ ∨ s = Finset.univ
  oriented : ∀ (K : Type) [Field K] (g : K), g*g = 5 →
    ∀ s : Finset (Index rs), Oriented g rs s ↔ s = ∅ ∨ s = Finset.univ
  finalTest : ∀ (K : Type) [Field K] (g : K), g*g = 5 →
    ∀ s : Finset (Index rs), Final g rs s ↔ s = ∅ ∨ s = Finset.univ

theorem assemble {rs : List Row} {d par : ℕ} {tag : ℕ → ℕ} {u v w t : ℤ}
    (len : Even rs.length) (hd : d % 40 = 13)
    (good : rs.all fun r => r.valid d) (supp : (rs.map Row.support).Nodup)
    (tags : tagsOK tag par rs.length rs 0) (check : squares rs u v w t) :
    Certificate rs d := by
  have hr : ∀ r ∈ rs, Certified r d := fun r h =>
    Row.certified (List.all_eq_true.mp good r h)
  have hn : ∀ s : Finset (Index rs), EvenNorm rs s ↔ s = ∅ ∨ s = Finset.univ := by
    intro s
    refine ⟨unique_norm hr tags, ?_⟩
    rintro (rfl | rfl)
    · simp [EvenNorm]
    · have hh := check
      simp only [squares,Bool.and_eq_true,beq_iff_eq] at hh
      refine ⟨by simpa [Index] using len, (u : ℚ), ?_⟩
      rw [← Int.cast_prod, prod_index rs Row.N, hh.1.1, Int.cast_mul]
  refine ⟨hd,hr,distinct_support hr supp,hn,?_,?_⟩
  · intro K _ g hg s
    refine ⟨fun h => (hn s).mp h.1, ?_⟩
    rintro (rfl | rfl)
    · simp [Oriented, EvenNorm]
    · exact (full len check g hg).1
  · intro K _ g hg s
    refine ⟨fun h => (hn s).mp h.1.1, ?_⟩
    rintro (rfl | rfl)
    · simp [Final, Oriented, EvenNorm]
    · exact full len check g hg

namespace L42
theorem certificate : Certificate rows residue :=
  assemble (by rw [size]; decide) mod40 good supports dualCheck roots
end L42
namespace L76
theorem certificate : Certificate rows residue :=
  assemble (by rw [size]; decide) mod40 good supports dualCheck roots
end L76
end CasselsRelations

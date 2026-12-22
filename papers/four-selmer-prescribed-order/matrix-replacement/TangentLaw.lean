import TangentPick

/-! What is required of the arithmetic pairing here is Cassels' general
tangent formula at two projected conics. There is no prescribed sign
at any finite place and no assertion of equidistribution. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical

/-- Availability of nonvanishing representatives and evaluation of the
pairing by local tangents. At infinity the target is positive, see
`at_infinity`. This is an input about the arithmetic pairing. -/
structure Tangents {A : ℕ} (a c : Point A) (q : ℕ) (value : ℂ) : Prop where
  available : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p)
  rule : ∀ f : ℕ → ℂ, f.HasFiniteMulSupport →
    (∀ p : ℕ, ¬p.Prime → f p = 1) →
    (∀ p : ℕ, ∀ [Fact p.Prime], ∃ s : Site a c p, s.symbol q = f p) →
    value = ∏ᶠ p : ℕ, f p

def RamUnits {A : ℕ} (a : Point A) : Prop :=
  ∀ p : ℕ, ∀ [Fact p.Prime], p ∣ A → ‖(a.N:ℚ_[p]) / A‖ = 1

structure Target (A q : ℕ) : Prop where
  free : Squarefree A
  eight : q % 8 = 1
  splits : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ A ∨ SplitAt A p

variable {A q : ℕ} {a c : Point A} {value : ℂ}
theorem Tangents.formula (h : Tangents a c q value) (b : Choices)
    (e : Target A q) (ha : RamUnits a) (hc : RamUnits c) :
    value = a.product b q * c.product b q := by
  have hq : q ≠ 0 := by have := e.eight; omega
  rw [Point.product,Point.product,← finprod_mul_distrib (a.finite b hq) (c.finite b hq)]
  refine h.rule _ ((a.finite b hq).mul (c.finite b hq)) ?_ ?_
  · intro p hp
    have hn : ¬SplitAt A p := fun h => hp h.1
    simp [Point.symbol,hn]
  intro p inst
  by_cases hs : SplitAt A p
  · exact tangent_split a c b hs hq
  simp only [Point.symbol,dite_eq_right hs,one_mul]
  by_cases ht : p = 2
  · obtain ⟨s⟩ := h.available p
    exact ⟨s,s.at_two ht e.eight⟩
  by_cases hd : p ∣ A
  · exact at_ram a c ht e.free hd hq (ha _ hd) (hc _ hd)
  have ns : ¬IsSquare (A:ZMod p) := fun hz =>
    hs ⟨inst.out,ht,mt (CharP.cast_eq_zero_iff _ p _).mp hd,hz⟩
  have hu : ¬ p ∣ q := fun hp => hs ((e.splits p inst.out hp).resolve_left hd)
  obtain ⟨s⟩ := h.available p
  exact ⟨s,s.inert ht ns hu⟩

/-- The two norm points contain the same factor, counted twice. -/
theorem Tangents.cancel {j f g : Point A} (h : Tangents (j.mul f) (j.mul g) q value)
    (b : Choices) (e : Target A q) (ha : RamUnits (j.mul f)) (hc : RamUnits (j.mul g)) :
    value = f.product b q * g.product b q := by
  have hq : q ≠ 0 := by have := e.eight; omega
  rw [h.formula b e ha hc,Point.product_mul _ _ _ hq,Point.product_mul _ _ _ hq,
    mul_mul_mul_comm,Point.product_square _ _ hq,one_mul]

#print axioms Tangents.formula
#print axioms Tangents.cancel
end
end FourSelmer.Place

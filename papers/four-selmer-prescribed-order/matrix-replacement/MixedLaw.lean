import MixedInert
import MixedSplit
/-! Exact mixed contribution away from the single source prime.
This stage does not require an overlap. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {a B : ℕ} [Fact a.Prime] {e : Point a} {R : ℚ} {value z : ℂ}

structure Away (a B : ℕ) (R : ℚ) : Prop where
  target : Target a B
  inert : ∀ p : ℕ, ∀ [Fact p.Prime], p ≠ 2 → ¬IsSquare (a:ZMod p) →
    ‖(R:ℚ_[p])‖ = 1 ∨ IsSquare (B:ℚ_[p])

def spike (a : ℕ) (z : ℂ) (p : ℕ) := if p = a then z else 1

theorem MixedTangents.from_ram (t : MixedTangents e R B value)
    (b : Choices) (e' : Away a B R)
    (hi : ∀ p : ℕ, ∀ [Fact p.Prime], ‖(e.N:ℚ_[p])‖ ≤ 1)
    (hz : ∃ s : MSite e R a, s.symbol B = z) :
    value = (e.mul (twiceRoot (Fact.out : a.Prime).ne_zero)).product b B * z := by
  have ha := (Fact.out : a.Prime).ne_zero
  have hb : B ≠ 0 := by have := e'.target.eight; omega
  have fh : (spike a z).HasFiniteMulSupport := by
    refine (Set.finite_singleton a).subset ?_
    intro p hp
    exact (show p = a from by by_contra hn; exact hp (ite_eq_right hn))
  have eh : ∏ᶠ p, spike a z p = z :=
    (finprod_eq_single _ a (fun _ h => ite_eq_right h)).trans (ite_eq_left rfl)
  have cf := (e.mul (twiceRoot ha)).finite b hb
  rw [Point.product,←eh,←finprod_mul_distrib cf fh]
  refine t.rule _ (cf.mul fh) ?_ ?_
  · intro p hp
    have hn : ¬SplitAt a p := fun h => hp h.1
    have he : p ≠ a := fun h => hp (h.symm ▸ Fact.out)
    simp [Point.symbol,hn,spike,he]
  intro p inst
  by_cases he : p = a
  · subst p
    have hn : ¬SplitAt a a := fun h => h.2.2.1 ((CharP.cast_eq_zero_iff _ a _).2 (dvd_refl _))
    rw [Point.symbol,dite_eq_right hn,one_mul,spike,ite_eq_left rfl]; exact hz
  rw [spike,ite_eq_right he,mul_one]
  by_cases hs : SplitAt a p
  · exact MSite.split_place _ ha b hs
  rw [Point.symbol,dite_eq_right hs]
  obtain ⟨s⟩ := t.available p
  have hb' : (B:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb
  refine ⟨s,?_⟩
  by_cases ht : p = 2
  · subst p
    exact s.trivial hb' (Units.isSquare_coe_iff.mpr
      (FourSelmer.Local.target_square e'.target.eight (u:=Units.mk0 (B:ℚ_[2]) hb') rfl))
  have hd : ¬p ∣ a := fun h => he ((Nat.prime_dvd_prime_iff_eq inst.out Fact.out).mp h)
  have ns : ¬IsSquare (a:ZMod p) := fun h =>
    hs ⟨inst.out,ht,mt (CharP.cast_eq_zero_iff _ p _).mp hd,h⟩
  have hu : ¬p ∣ B := fun h => hs ((e'.target.splits p inst.out h).resolve_left hd)
  rcases e'.inert p ht ns with h|h
  · exact s.inert ht ns hu (hi _) h
  · exact s.trivial hb' h

#print axioms MixedTangents.from_ram
end
end FourSelmer.Place

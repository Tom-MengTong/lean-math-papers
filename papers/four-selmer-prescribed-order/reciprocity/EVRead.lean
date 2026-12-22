import RCSide
import MixedRead
import CVSplice

/-! Existential dual of the full comparison. Witnesses have finite
support, and the same projective point evaluates both lines. -/
noncomputable section
open scoped Classical
open Finset FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Place

/-- A finite product of admissible readings. No sign or support set
is prescribed. -/
def Reading (ok : ∀ p : ℕ, [Fact p.Prime] → ℂ → Prop) (v : ℂ) : Prop :=
  ∃ f : ℕ → ℂ, f.HasFiniteMulSupport ∧ (∀ p : ℕ, ¬p.Prime → f p = 1) ∧
    (∀ p : ℕ, ∀ [Fact p.Prime], ok p (f p)) ∧ v = ∏ᶠ p, f p

namespace Cover.Other
variable {U V a b c : ℚ} (i : Other) (L : Line b c (U+V)) (R : i.Face U V a b c)

def Observed (q : ℕ) (value : ℂ) : Prop := Reading (fun p [_] v => i.AtPrime L R q p v) value

theorem compare {q : ℕ} {v w : ℂ} (f : i.Formula L R q v) (h : i.Observed L R q w) :
    v = w := by
  obtain ⟨g,hg,hn,hp,rfl⟩ := h
  exact f g hg hn hp
end Cover.Other

variable {A q : ℕ} {a c : Point A}
def Site.Reads (a c : Point A) (q : ℕ) (value : ℂ) : Prop :=
  Reading (fun p [_] v => ∃ s : Site a c p, s.symbol q = v) value

def MSite.Reads (a : Point A) (R : ℚ) (q : ℕ) (value : ℂ) : Prop :=
  Reading (fun p [_] v => ∃ s : MSite a R p, s.symbol q = v) value

theorem Site.read (available : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p))
    (b : Choices) (e : Target A q) (ha : RamUnits a) (hc : RamUnits c) :
    Site.Reads a c q (a.product b q * c.product b q) := by
  have hq : q ≠ 0 := by have := e.eight; omega
  rw [Point.product,Point.product,← finprod_mul_distrib (a.finite b hq) (c.finite b hq)]
  refine ⟨_,((a.finite b hq).mul (c.finite b hq)),?_,?_,rfl⟩
  · intro p hp
    have hn : ¬SplitAt A p := fun h => hp h.1
    simp [Point.symbol,hn]
  intro p inst
  by_cases hs : SplitAt A p
  · exact tangent_split a c b hs hq
  simp only [Pi.mul_apply,Point.symbol,dite_eq_right hs,one_mul]
  by_cases ht : p = 2
  · obtain ⟨s⟩ := available p
    exact ⟨s,s.at_two ht e.eight⟩
  by_cases hd : p ∣ A
  · exact at_ram a c ht e.free hd hq (ha _ hd) (hc _ hd)
  have ns : ¬IsSquare (A:ZMod p) := fun hz =>
    hs ⟨inst.out,ht,mt (CharP.cast_eq_zero_iff _ p _).mp hd,hz⟩
  have hu : ¬ p ∣ q := fun hp => hs ((e.splits p inst.out hp).resolve_left hd)
  obtain ⟨s⟩ := available p
  exact ⟨s,s.inert ht ns hu⟩

open Recip
theorem Recip.Both.read {n h : ℕ} {m : List ℕ} {Q I J : Finset ℕ} {u v : ℚ}
    (H : Pool8 h Q) (hm : m ∈ tuples n Q)
    (s : Both m I u v) (t : Both m J u v)
    {a c : Point (modulus I)} (ha : a.N = u) (hc : c.N = v)
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (Site a c p)) :
    Site.Reads a c (modulus J) (sgn (value (u*v) I J)) := by
  rw [Both.evaluate H hm s t ha hc choices]
  exact Site.read av choices (pool_target H hm s.sub t.sub)
    (s.ram _ (.inl ha)) (s.ram _ (.inr hc))

#print axioms Recip.Both.read
end FourSelmer.Place

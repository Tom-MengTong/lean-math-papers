import SplitRead
import AvoidList
import SymbolReader

/-! Choose one norm solution for each source and norm argument. The
choice works at all possible moving targets in this window and hence
does not change when the tuple is completed differently. -/
open Finset FourSelmer.Replace FourSelmer.Short FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical
variable {A U q h : ℕ} {I Q : Finset ℕ}

def Ready (h : ℕ) (I : Finset ℕ) (U : ℕ) :=
  I.Nonempty ∧ Pool ⌊cutoff h⌋₊ I ∧ Eligible I U

def datum (b : Choices) (g : Ready h I U) : Short.Local (modulus I) U :=
  g.2.2.conditions.localData g.2.1 g.1 g.2.2.free g.2.2.odd b

variable (H : Pool8 h Q) (b : Choices) (g : Ready h I U)

include H g in
lemma move_assumptions (q : ℕ) (hq : q ∈ Q \ I) :
    q.Prime ∧ (2:ZMod q) ≠ 0 ∧ (modulus I:ZMod q) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hq
  have hp := (H.basic q h₁).1
  have he : ¬ q ∣ modulus I := fun e => h₂ <| by
    rw [←factors_eq g.2.1]
    exact Nat.mem_primeFactors.mpr ⟨hp,e,g.2.1.sqfree.ne_zero⟩
  refine ⟨hp,?_,mt (CharP.cast_eq_zero_iff (ZMod q) q _).mp he⟩
  have ho := H.eight _ h₁
  have hn : ¬ q ∣ 2 := fun e => by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e
    omega
  simpa using mt (CharP.cast_eq_zero_iff (ZMod q) q 2).mp hn

def pick (H : Pool8 h Q) (b : Choices) (g : Ready h I U) : Reduced (datum b g) :=
  ((datum b g).avoid_list (Q \ I) (move_assumptions H g)).choose

lemma pick_good (hq : q ∈ Q) (hi : q ∉ I) : ¬q ∣ (pick H b g).z :=
  ((datum b g).avoid_list (Q \ I) (move_assumptions H g)).choose_spec q (mem_sdiff.mpr ⟨hq,hi⟩)

def moving (H : Pool8 h Q) (b : Choices) (I : Finset ℕ) (U q : ℕ) : ℂ :=
  if g : Ready h I U then T (pick H b g) b q else 1

include H g in
lemma effective (hs : I ⊆ Q) (hq : q ∈ Q) (hi : q ∉ I)
    (ht : ∀ s ∈ I, jacobiSym (s:ℤ) q = 1) (hu : jacobiSym (U:ℤ) q = 1) :
    moving H b I U q = reading b h I U q := by
  have hp := (H.basic _ hq).1
  let : Fact q.Prime := ⟨hp⟩
  have hr := product_symbol ht
  have h4 := (H.basic _ hq).2.1
  have f : Test q (modulus I) U (b.atPrime (modulus I) q) := by
    refine ⟨b.sq _ _ hp hr,(move_assumptions H g q (mem_sdiff.mpr ⟨hq,hi⟩)).2.1,
      ((ZMod.isUnit_iff_coprime U q).mpr (coprime_of_one hp hu)).ne_zero,?_,source_split H hs hq ht⟩
    rw [symbol,jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one h4)),
      ZMod.χ₄_nat_one_mod_four h4,Int.cast_one]
  rw [moving,dite_eq_left g,reading,dite_eq_left (show _ ∧ _ ∧ _ from g)]
  exact T_value (pick H b g) b rfl h4 hp f (b.ne hp hr) (pick_good H b g hq hi)

#print axioms pick_good
#print axioms effective
end
end FourSelmer.Place

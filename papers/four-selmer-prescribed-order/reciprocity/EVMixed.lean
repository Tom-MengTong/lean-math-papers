import EVRead

/-! Actual choices of points for the rectangular entries. This includes
the ramified prime even when it also divides the target. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
open scoped Classical

variable {a B : ℕ} [Fact a.Prime] {e : Point a} {R : ℚ} {z : ℂ}
theorem MSite.read_ram
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite e R p))
    (b : Choices) (e' : Away a B R)
    (hi : ∀ p : ℕ, ∀ [Fact p.Prime], ‖(e.N:ℚ_[p])‖ ≤ 1)
    (hz : ∃ s : MSite e R a, s.symbol B = z) :
    MSite.Reads e R B ((e.mul (twiceRoot (Fact.out : a.Prime).ne_zero)).product b B * z) := by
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
  refine ⟨_,cf.mul fh,?_,?_,rfl⟩
  · intro p hp
    have hn : ¬SplitAt a p := fun h => hp h.1
    have he : p ≠ a := fun h => hp (h.symm ▸ Fact.out)
    simp [Point.symbol,hn,spike,he]
  intro p inst
  dsimp only [Pi.mul_apply]
  by_cases he : p = a
  · subst p
    have hn : ¬SplitAt a a := fun h => h.2.2.1 ((CharP.cast_eq_zero_iff _ a _).2 (dvd_refl _))
    rw [Point.symbol,dite_eq_right hn,one_mul,spike,ite_eq_left rfl]; exact hz
  rw [spike,ite_eq_right he,mul_one]
  by_cases hs : SplitAt a p
  · exact MSite.split_place _ ha b hs
  rw [Point.symbol,dite_eq_right hs]
  obtain ⟨s⟩ := av p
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

end
noncomputable section
variable {n h a U : ℕ} {Q J : Finset ℕ} {m : List ℕ} {j k : ℤ}
    {e g : Point a} {v : Bit} {R : ℚ} [Fact a.Prime]

theorem MSite.read_mixed
    (av : ∀ p : ℕ, ∀ [Fact p.Prime], Nonempty (MSite e R p))
    (H : Pool8 h Q) (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset)
    (hj : J ⊆ m.toFinset) (hy : Eligible J U)
    (hR : R = 2 * twist m * U ∨ R = -(2 * twist m * U))
    (hi : ∀ p : ℕ, ∀ [Fact p.Prime], ‖(e.N:ℚ_[p])‖ ≤ 1)
    (he : ‖(e.N:ℚ_[a])/a‖ = 1) (hg : ‖(g.N:ℚ_[a])/a‖ = 1)
    (hR' : e.N - g.N = R) (h : g.N*(k:ℚ) = e.N*(j:ℚ)) (hk : (k:ZMod a) ≠ 0)
    (hne : a ∈ J → (j:ZMod a) / (k:ZMod a) ≠ 1) (b : Choices) :
    MSite.Reads e R (modulus J) (sgn (mixedCode e b J ((j:ZMod a) / (k:ZMod a)))) := by
  have h8 := H.eight a (from_tuple hm ha)
  have hB := ((H.in_tuple hm).restrict hj).sqfree.ne_zero
  have ho := mixed_away H hm ha hj hy hR
  rw [code_sign _ _ _ (fun q hq => (H.in_tuple hm _ (hj hq)).1.ne_zero)
    (fun _ => base_at _ (by omega) he) hne]
  refine MSite.read_ram av b ho hi ?_
  split
  · next hJ =>
    exact MSite.ram h8 he hg hR' h hk (hne hJ) hB (dvd_prod_of_mem (fun q => q) hJ)
      (target_square_remove H hm ha hj hJ)
  · next hJ =>
    obtain ⟨s⟩ := av a
    exact ⟨s,s.trivial (Nat.cast_ne_zero.mpr hB) (target_square_other H hm ha hj hJ)⟩

#print axioms MSite.read_mixed
end
end FourSelmer.Place

import TangentLaw
/-! Support calculations for arbitrary subproducts of one admissible tuple.
The norm argument apart from ±2d only has to be a unit on the source. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Place
noncomputable section
variable {n h q p : ℕ} {m : List ℕ} {I J Q : Finset ℕ}
  (H : Pool8 h Q) (hm : m ∈ tuples n Q)

lemma eight_prod (e : ∀ q ∈ I, q%8 = 1) : modulus I % 8 = 1 := by
  induction I using Finset.induction_on with
  | empty => simp [modulus]
  | @insert q I h ih =>
    have hi := ih (fun s hs => e s (mem_insert_of_mem hs))
    rw [show modulus (insert q I) = q * modulus I from prod_insert h,Nat.mul_mod,
      e _ (mem_insert_self _ _),hi]

lemma factor_mem {K : ℕ} (g : Pool K I) (hp : p.Prime) (hd : p ∣ modulus I) :
    p ∈ I := by
  have t := Nat.mem_primeFactors.mpr ⟨hp,hd,g.sqfree.ne_zero⟩
  rwa [factors_eq g] at t

lemma from_tuple (hm : m ∈ tuples n Q) : m.toFinset ⊆ Q :=
  fun _ h => ((mem_tuples _ _ _).mp hm).2.1 _ (List.mem_toFinset.mp h)

include H hm
theorem pool_target (hi : I ⊆ m.toFinset) (hj : J ⊆ m.toFinset) :
    Target (modulus I) (modulus J) := by
  have g := H.in_tuple hm
  refine ⟨(g.restrict hi).sqfree,eight_prod (fun q hq => H.eight _ (from_tuple hm (hj hq))),?_⟩
  intro p hp hd
  have hs := hj (factor_mem (g.restrict hj) hp hd)
  by_cases he : p ∈ I
  · exact Or.inl (dvd_prod_of_mem (fun a => a) he)
  have ht : ∀ s ∈ I, jacobiSym (s:ℤ) p = 1 := fun s h =>
    H.together hm (List.mem_toFinset.mp (hi h)) (List.mem_toFinset.mp hs)
      (by rintro rfl; exact he h)
  have hb := product_symbol ht
  have h4 := (g p hs).2.1
  let _ : Fact p.Prime := ⟨hp⟩
  have ha := ((ZMod.isUnit_iff_coprime _ _).mpr (coprime_of_one hp hb)).ne_zero
  exact Or.inr (split_of_root (by omega) ha (choices.sq _ _ hp hb))

theorem pool_scale (hi : I ⊆ m.toFinset) [Fact p.Prime] (hd : p ∣ modulus I) :
    ‖(twist m:ℚ_[p]) / modulus I‖ = 1 := by
  have g := H.in_tuple hm
  have ht : twist m = modulus (m.toFinset \ I) * modulus I := (prod_sdiff hi).symm
  have hn : (modulus I:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (g.restrict hi).sqfree.ne_zero
  rw [ht,Nat.cast_mul,mul_div_cancel_right₀ _ hn]
  refine outside_unit (fun h => ?_)
  have hs := factor_mem (g.restrict (sdiff_subset (s:=m.toFinset) (t:=I))) Fact.out h
  exact (mem_sdiff.mp hs).2 (factor_mem (g.restrict hi) Fact.out hd)

theorem pool_ram (hi : I ⊆ m.toFinset) {a : Point (modulus I)} {x : ℚ}
    (he : a.N = 2 * twist m * x ∨ a.N = -(2 * twist m * x))
    (hu : ∀ p ∈ I, ∀ [Fact p.Prime], ‖(x:ℚ_[p])‖ = 1) : RamUnits a := by
  intro p inst hd
  have hi' := factor_mem ((H.in_tuple hm).restrict hi) inst.out hd
  have ho := H.eight _ (from_tuple hm (hi hi'))
  have hy : p ≠ 2 := by omega
  have hz : ‖(2:ℚ_[p]) * twist m * x / modulus I‖ = 1 := by
    rw [mul_div_right_comm,mul_div_assoc,norm_mul,norm_mul,hu _ hi',double_unit hy,
      pool_scale H hm hi hd,one_mul,mul_one]
  rcases he with e|e
  · rw [e]; push_cast; exact hz
  · rw [e]; push_cast; rw [neg_div,norm_neg]; exact hz

#print axioms pool_ram
#print axioms pool_target
end
end FourSelmer.Place

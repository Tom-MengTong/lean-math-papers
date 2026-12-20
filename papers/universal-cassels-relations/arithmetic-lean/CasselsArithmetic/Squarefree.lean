module

public import CasselsArithmetic.InertParity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open Finset

theorem rational_normal (u : ℚˣ) :
    ∃ v : ℚˣ, ∃ z : ℤ, (v:ℚ) = z ∧ Squarefree z.natAbs ∧ value u = value v := by
  obtain ⟨t,z,eq,sf⟩ := exists_sq_mul_squarefree ((u:ℚ).num * ((u:ℚ).den:ℤ))
  have d : ((u:ℚ).den:ℚ) ≠ 0 := by exact_mod_cast (u:ℚ).den_ne_zero
  have e : (u:ℚ) = (z:ℚ)*((t:ℚ)/(u:ℚ).den)^2 := by
    have f := congrArg (fun n : ℤ => (n:ℚ)) eq
    push_cast at f
    conv_lhs => rw [← Rat.num_div_den (u:ℚ)]
    field_simp
    linear_combination -f
  obtain ⟨v,m,k⟩ := value_factor e
  exact ⟨v,z,m,Int.squarefree_natAbs.mpr sf,k⟩

theorem class_normal (x : ScalarH ℚ) :
    ∃ v : ℚˣ, ∃ z : ℤ, (v:ℚ) = z ∧ Squarefree z.natAbs ∧ x = value v := by
  obtain ⟨u,h⟩ := kummerMap_surjective (two_unit ℚ) (.ofAdd x)
  have e : value u = x := congrArg Multiplicative.toAdd h
  rw [← e]
  exact rational_normal u

theorem int_norm_eq {p : ℕ} [Fact p.Prime] (z : ℤ) :
    ‖(z.natAbs : ℚ_[p])‖ = ‖(z : ℚ_[p])‖ := by
  rcases le_total 0 z with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
  rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,norm_neg]

variable {J : Type} [Fintype J] {q g : J → ℕ} {D : ℕ}
theorem supported (s : SplitData D q g) {z : ℤ} (sf : Squarefree z.natAbs)
    (h : ∀ (p : ℕ) [Fact p.Prime], p ≠ 5 → (∀ i, p ≠ q i) → EvenVal (z:ℚ_[p])) :
    ∃ (a c : F) (w : J → F), z = scalar q a c w := by
  let S := z.natAbs.primeFactors
  let w (i : J) : F := if q i ∈ S then 1 else 0
  have r : (∏ i, if w i = 0 then 1 else q i) = ∏ p ∈ S.erase 5,p := by
    have eq (i : J) : (if w i = 0 then 1 else q i) = if q i ∈ S then q i else 1 := by
      by_cases e : q i ∈ S <;> simp [w,e]
    simp only [eq,← Finset.prod_filter]
    refine prod_bij (fun i _ => q i) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun i m => mem_erase.mpr ⟨(s.large i).ne',(mem_filter.mp m).2⟩
    · exact fun _ _ _ _ e => s.inj e
    · intro p hp
      obtain ⟨n,f⟩ := mem_erase.mp hp
      obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp f
      have ex : ∃ i, p = q i := by
        by_contra! no
        let _ := Fact.mk pr
        exact uniform_odd ((int_norm_eq z).symm.trans (norm_twist sf d)) (h p n no)
      obtain ⟨i,rfl⟩ := ex
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,f⟩,rfl⟩
  have m : ∃ c, mag q c w = z.natAbs := by
    by_cases five : 5 ∈ S
    · refine ⟨1,?_⟩
      simp only [mag,one_ne_zero,ite_false,r]
      exact (mul_prod_erase S id five).trans (Nat.prod_primeFactors_of_squarefree sf)
    refine ⟨0,?_⟩
    simp only [mag,ite_true,one_mul,r,erase_eq_of_notMem five]
    exact Nat.prod_primeFactors_of_squarefree sf
  obtain ⟨c,hc⟩ := m
  rcases le_total 0 z with t|t
  · exact ⟨0,c,w,by simp [scalar,sign,hc,abs_of_nonneg t]⟩
  exact ⟨1,c,w,by simp [scalar,sign,hc,abs_of_nonpos t]⟩

end
end CasselsRelations.Arith

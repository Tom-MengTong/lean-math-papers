import Unordered

/-! Section 8. Count overlaps on the actual products, retaining the
factorial comparison to ordered cliques. -/
open Finset
namespace FourSelmer
noncomputable section
variable {n Z d e q : ℕ} {Q : Finset ℕ}

def collisions (D : Finset ℕ) (d : ℕ) := D.filter fun e => ¬d.Coprime e

theorem twist_pos (hq : Pool Z Q) (hd : d ∈ twists n Q) : 0 < d := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
  exact prod_pos fun _ hp => (hq _ (((mem_tuples _ _ _).mp hl).2.1 _ (List.mem_toFinset.mp hp))).1.pos

theorem twist_omega (hq : Pool Z Q) (hd : d ∈ twists n Q) : d.primeFactors.card = n := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hd
  rw [primeFactors_twist hq hl,List.toFinset_card_of_nodup (pairwise_distinct hq hl)]
  exact ((mem_tuples _ _ _).mp hl).1

theorem twist_split (hq : Pool Z Q) (he : e ∈ twists (n+1) Q) (hp : q ∈ e.primeFactors) :
    ∃ b ∈ twists n Q, q*b = e := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp he
  rw [primeFactors_twist hq hl,List.mem_toFinset] at hp
  have hp' := List.perm_cons_erase hp
  have hc := perm_tuple hq hl hp'
  have hn : q ∉ (l.erase q).toFinset :=
    fun h => (List.nodup_cons.mp (pairwise_distinct hq hc)).1 (List.mem_toFinset.mp h)
  have ht : l.erase q ∈ tuples n Q := by
    obtain ⟨ha,hb,hd⟩ := (mem_tuples _ _ _).mp hc
    exact (mem_tuples _ _ _).mpr ⟨Nat.succ.inj ha,fun v hv => hb v (List.mem_cons_of_mem _ hv),
      (List.pairwise_cons.mp hd).2⟩
  refine ⟨_,mem_image_of_mem twist ht,?_⟩
  unfold twist modulus
  rw [List.toFinset_eq_of_perm _ _ hp',List.toFinset_cons,prod_insert hn]

theorem collisions_le (hq : Pool Z Q) (hd : d ∈ twists (n+1) Q) :
    (collisions (twists (n+1) Q) d).card ≤ (n+1)*(twists n Q).card := by
  let B := d.primeFactors ×ˢ twists n Q
  have hs : collisions (twists (n+1) Q) d ⊆ B.image (fun z => z.1*z.2) := by
    intro e he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hd' := Nat.mem_primeFactors.mpr ⟨hp,hpd,(twist_pos hq hd).ne'⟩
    have he' := Nat.mem_primeFactors.mpr ⟨hp,hpe,(twist_pos hq he).ne'⟩
    obtain ⟨b,hb,h⟩ := twist_split hq he he'
    exact mem_image.mpr ⟨(p,b),mem_product.mpr ⟨hd',hb⟩,h⟩
  exact ((card_le_card hs).trans card_image_le).trans_eq
    (by unfold B; rw [card_product,twist_omega hq hd])

theorem collisions_ordered (hq : Pool Z Q) (hd : d ∈ twists (n+1) Q) :
    (n+1).factorial * ((collisions (twists (n+1) Q) d).card:ℝ) ≤
      ((n:ℝ)+1)^2 * count n Q := by
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (collisions_le hq hd))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [twist_card hq,Nat.factorial_succ]
  push_cast
  ring

#print axioms twist_split
#print axioms collisions_le
#print axioms collisions_ordered
end
end FourSelmer

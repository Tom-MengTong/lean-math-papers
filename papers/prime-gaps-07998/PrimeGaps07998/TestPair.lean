import PrimeGaps07998.TwoTags

/-! Evaluation of the sharp test on a word and on von Mangoldt. Both forms use exactly the same product and window. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open scoped ArithmeticFunction
open Truncated
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Sets ι} {f : Weights ι}
  {R S : Finset ℕ} {u v : ℕ → ℝ} {L c C t y z : ℝ} {T N : ℕ}

def entry (N T : ℕ) (y z : ℝ) (q : ℕ) :=
  ∑ k ∈ Ioc N T, Λ k * kernel y z k q

def view (N T : ℕ) (y z : ℝ) (R S : Finset ℕ) (u v : ℕ → ℝ) (k : ℕ) :=
  gate N T k * ∑ r ∈ R, ∑ s ∈ S, u r * v s * kernel y z k (r*s)

theorem view_inside : Inside T (view N T y z R S u v) := by
  intro k hk
  simp [view,gate,mem_Ioc,hk.not_ge]

theorem transpose {α β γ : Type} (I : Finset α) (J : Finset β) (K : Finset γ)
    (f : α → β → γ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f i j k) = ∑ j ∈ J, ∑ k ∈ K, ∑ i ∈ I, f i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem view_word :
    (∑ a ∈ full A, wtAt univ f a * view N T y z R S u v (prodAt univ a)) =
      total (twice R S A) (chosen ι) (twice u v f) N T y z := by
  unfold total
  rw [twice,adjoin_sum]
  simp only [view,mul_sum]
  rw [transpose]
  refine sum_congr rfl fun r _ => ?_
  rw [adjoin_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun a _ => ?_
  have he : prodAt (chosen ι) (addCoord r (addCoord s a)) = prodAt univ a :=
    prod_chosen r s a
  rw [he,twice,adjoin_weight,adjoin_weight,adjoin_prod,adjoin_prod,
    show r*(s*prodAt univ a) = prodAt univ a*(r*s) by ring,separated]
  ring

theorem view_mangoldt :
    test T (view N T y z R S u v) Λ =
      Masks.pair R S (fun r s => entry N T y z (r*s)) u v := by
  change (∑ k ∈ Icc 1 T, Λ k * view N T y z R S u v k) = _
  simp only [view,mul_sum]
  rw [transpose,Masks.pair]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  try dsimp only
  have he : ((Icc 1 T).filter fun k => k ∈ Ioc N T) = Ioc N T :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (by
      intro k hk;obtain ⟨hn,ht⟩ := mem_Ioc.mp hk;exact mem_Icc.mpr ⟨by omega,ht⟩))
  rw [entry,← he,sum_filter,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  unfold gate
  split <;> ring

end PrimeGaps.HB

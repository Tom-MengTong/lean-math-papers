import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The noncancelling tuples in the moment expansion. Both the inputs and
the slots are allowed to repeat. An injection of assignments is unnecessary. -/
open Finset
namespace FourSelmer.Replace
noncomputable section

variable {α ι : Type} [Fintype α] [DecidableEq ι]

def repeats (x : α → ι) : Prop :=
  ∀ q ∈ univ.image x, 2 ≤ #{i | x i = q}

theorem unique_position {x : α → ι} (h : ¬ repeats x) :
    ∃ i, ∀ j, x j = x i → j = i := by
  unfold repeats at h
  push Not at h
  obtain ⟨q,hq,hl⟩ := h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hq
  refine ⟨i,fun j hj => ?_⟩
  have he : j ∈ univ.filter (fun k => x k = x i) :=
    mem_filter.mpr ⟨mem_univ _,hj⟩
  exact card_le_one_iff.mp (show #{k | x k = x i} ≤ 1 by omega) he (by simp)

theorem image_half {x : α → ι} (h : repeats x) {k : ℕ}
    (hk : Fintype.card α = 2*k) : (univ.image x).card ≤ k := by
  have hs : ∑ q ∈ univ.image x, 2 ≤ Fintype.card α := by
    refine (sum_le_sum h).trans ?_
    rw [← card_eq_sum_card_image,card_univ]
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,hk] at hs
  omega

/-- Encode a list by its slot pattern and a filling of the k slots. -/
theorem slot_factor [Nonempty ι] {x : α → ι} {k : ℕ} (h : (univ.image x).card ≤ k) :
    ∃ a : α → Fin k, ∃ b : Fin k → ι, b ∘ a = x := by
  classical
  let S := univ.image x
  let e := Fintype.equivFin (↥S)
  have hc : Fintype.card (↥S) ≤ k := (Fintype.card_coe S).trans_le h
  let enc (q : ↥S) : Fin k := (e q).castLE hc
  have hinj : Function.Injective enc :=
    fun p q he => e.injective (Fin.ext (congrArg (fun a : Fin k => a.val) he))
  let dec := Function.extend enc Subtype.val (fun _ => Classical.arbitrary ι)
  refine ⟨fun i => enc ⟨x i,mem_image_of_mem x (mem_univ i)⟩,dec,?_⟩
  funext i
  exact hinj.extend_apply Subtype.val (fun _ => Classical.arbitrary ι)
    ⟨x i,mem_image_of_mem x (mem_univ i)⟩

def collisions (α ι : Type) [Fintype α] [Fintype ι] [DecidableEq ι] : Finset (α → ι) := by
  classical
  exact univ.filter repeats

variable [Fintype ι]

theorem collision_bound [Nonempty ι] {k : ℕ} (hk : Fintype.card α = 2*k) :
    (collisions α ι).card ≤ k^(2*k) * (Fintype.card ι)^k := by
  classical
  let join := fun a : (α → Fin k) × (Fin k → ι) => a.2 ∘ a.1
  have hs : collisions α ι ⊆ univ.image join := by
    intro x hx
    obtain ⟨a,b,he⟩ := slot_factor (image_half (mem_filter.mp hx).2 hk)
    exact mem_image.mpr ⟨(a,b),mem_univ _,he⟩
  exact (card_le_card hs).trans (card_image_le.trans (by
    simp [Fintype.card_prod,hk]))

#print axioms collision_bound
#print axioms unique_position
end
end FourSelmer.Replace

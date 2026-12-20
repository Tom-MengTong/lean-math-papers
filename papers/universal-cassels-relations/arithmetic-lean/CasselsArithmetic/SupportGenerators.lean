module

public import CasselsArithmetic.TateCriterion
public import CasselsRelations.Positions
public import Mathlib.Algebra.FiniteSupport.Basic

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open QuotientAddGroup

variable {n : ℕ} {S : Type} [AddCommGroup S]

/-- The normalized coordinate classes together with the marked class
generate the unreduced group. -/
def Generates (l : Vec n →+ S) (t : S) : Prop :=
  ∀ H : AddSubgroup S, t ∈ H → (∀ i, l (unitVec i) ∈ H) → H = ⊤

theorem coordinate_generation (l : Vec n →+ S) (t : S) (tt : t+t = 0)
    (e : Vec n ≃+ S ⧸ pairSub t tt) (r : ∀ x, e x = (l x : S ⧸ pairSub t tt)) :
    Generates l t := by
  intro H ht hv
  apply top_unique
  intro y _
  obtain ⟨x,h⟩ := e.surjective ↑y
  have hx : l x ∈ H := by
    have w : x = ∑ i, (Pi.single i (x i) : Vec n) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [w, map_sum]
    apply H.sum_mem
    intro i _
    by_cases u : x i = 0
    · simp [u]
    · have u' : x i = 1 :=
        two_ext (by rw [F,Nat.card_zmod]) (iff_of_false u one_ne_zero)
      rw [u']
      exact hv i
  have m : y - l x ∈ pairSub t tt := by
    rw [← eq_zero_iff,← mk'_apply,map_sub,mk'_apply,mk'_apply,← r,h,sub_self]
  have q : y - l x ∈ H := by
    rcases (show y - l x = 0 ∨ y - l x = t from m) with u|u
    · rw [u]; exact H.zero_mem
    · rw [u]; exact ht
  simpa only [sub_add_cancel] using H.add_mem q hx

def probes (l : Vec n →+ S) (t : S) : Option (Fin n) → S
  | none => t
  | some i => l (unitVec i)

theorem support_probes {l : Vec n →+ S} {t : S} (g : Generates l t)
    (f : Nat.Primes → (S →+ ZMod 2)) :
    Function.HasFiniteSupport f ↔
      ∀ j, Function.HasFiniteSupport (fun p => f p (probes l t j)) := by
  constructor
  · intro h j
    refine Set.Finite.subset h ?_
    intro p hp h0
    exact hp (DFunLike.congr_fun h0 (probes l t j))
  intro h
  refine (Set.finite_iUnion (fun j => show (Function.support
    (fun p => f p (probes l t j))).Finite from h j)).subset ?_
  intro p hp
  by_contra a
  have v : ∀ j, probes l t j ∈ (f p).ker := by
    intro j
    exact AddMonoidHom.mem_ker.mpr (by
      by_contra k
      exact a (Set.mem_iUnion.mpr ⟨j,k⟩))
  have u := g (f p).ker (v none) (fun i => v (some i))
  exact hp (AddMonoidHom.ext fun y =>
    AddMonoidHom.mem_ker.mp (show y ∈ (f p).ker by rw [u]; trivial))

end
end CasselsRelations.Arith

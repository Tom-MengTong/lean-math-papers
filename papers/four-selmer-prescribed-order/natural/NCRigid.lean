import NCBoundary

/-! The entire centralizer of the evaluated connecting maps consists
of 0 and 1. First take a vector in the image of a nontrivial projection.
A second vector is forced by the absence of a stable order-four line. -/
open FourSelmer.Favored
noncomputable section
namespace FourSelmer.Boundary

lemma ext_pair {V : Type} [AddCommGroup V] (n : Nat.card V = 4)
    (f g : V →+ V) {x y : V} (a : x ≠ 0) (b : y ≠ 0) (c : y ≠ x)
    (u : f x = g x) (v : f y = g y) : f = g := by
  let S := (f-g).ker
  have p (z : V) : z ∈ S ↔ f z = g z := by
    rw [AddMonoidHom.mem_ker,AddMonoidHom.sub_apply,sub_eq_zero]
  let X : S := ⟨x,(p x).mpr u⟩
  let Y : S := ⟨y,(p y).mpr v⟩
  have s : X ≠ 0 := fun e => a (congrArg Subtype.val e)
  have t : Y ≠ 0 := fun e => b (congrArg Subtype.val e)
  have : Finite V := (Nat.card_pos_iff.mp (n.symm ▸ (by decide : 0<4))).2
  have d : Nat.card S ∣ (2:ℕ)^2 :=
    ⟨S.index,by rw [Nat.mul_comm,S.index_mul_card,n];rfl⟩
  obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  interval_cases k
  · have j := (Nat.card_eq_one_iff_unique.mp (by exact e : Nat.card S = 1)).1
    exact (s (j.elim _ _)).elim
  · obtain ⟨z,_,w⟩ := (Nat.card_eq_two_iff' (0 : S)).mp e
    exact (c (congrArg Subtype.val ((w _ t).trans (w _ s).symm))).elim
  have r := S.eq_top_of_card_eq (e.trans n.symm)
  apply AddMonoidHom.ext
  intro z
  exact (p z).mp (by rw [r];exact AddSubgroup.mem_top z)

variable {G M : Type} [AddCommGroup M] {A : G → M →+ M}

theorem rigid (h : Action A) (g : NoFour A) {τ : G}
    (j : ∀ x, A τ (A τ x) = x)
    (p : delta h τ ≠ 0) (q : delta h τ ≠ AddMonoidHom.id _)
    (f : two M →+ two M) (e : ∀ σ x, f (delta h σ x) = delta h σ (f x)) :
    f = 0 ∨ f = AddMonoidHom.id _ := by
  obtain ⟨w,u⟩ : ∃ w, delta h τ w ≠ 0 := by
    by_contra! v
    exact p (AddMonoidHom.ext v)
  let x := delta h τ w
  have t : delta h τ x = x := project h j w
  have a : delta h τ (f x) = f x := (e τ x).symm.trans (congrArg f t)
  obtain ⟨σ,b,c⟩ := moves h g x u
  by_cases r : f x = 0
  · left
    apply ext_pair h.size _ _ u b c r
    rw [e,r,map_zero,AddMonoidHom.zero_apply]
  have s : f x = x := by
    by_contra z
    exact q (ext_pair h.size _ _ u r z t a)
  right
  apply ext_pair h.size _ _ u b c s
  rw [e,s,AddMonoidHom.id_apply]

#print axioms rigid
end FourSelmer.Boundary

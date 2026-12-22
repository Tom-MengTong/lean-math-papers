import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

/-! Group structure in Section 2. First remove all cyclic factors except
those of orders 2 and 4. -/
noncomputable section
namespace FourSelmer.GroupType

def split {ι : Type} (p : ι → Prop) [DecidablePred p] (n : ι → ℕ) :
    ((i : ι) → ZMod (n i)) ≃+
    ((i : {i // p i}) → ZMod (n i.val)) × ((i : {i // ¬ p i}) → ZMod (n i.val)) where
  toEquiv := Equiv.piEquivPiSubtypeProd p (fun i => ZMod (n i))
  map_add' _ _ := rfl

def switch {m n : ℕ} (e : m = n) : ZMod m ≃+ ZMod n := by
  subst n
  exact AddEquiv.refl _

def rename {I J : Type} (e : I ≃ J) (m : ℕ) : (I → ZMod m) ≃+ (J → ZMod m) where
  toEquiv := Equiv.arrowCongr e (Equiv.refl _)
  map_add' _ _ := rfl

abbrev shape (u v : ℕ) := (Fin u → ZMod 2) × (Fin v → ZMod 4)

theorem decompose (G : Type*) [AddCommGroup G] [Finite G] (h : ∀ g : G, 4 • g = 0) :
    ∃ u v : ℕ, Nonempty (G ≃+ shape u v) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let E := e.trans (DirectSum.addEquivProd (fun i => ZMod (n i)))
  have hc (i : ι) : n i = 2 ∨ n i = 4 := by
    let v : (i : ι) → ZMod (n i) := fun _ => 1
    have he : 4 • v = 0 := by simpa using congrArg E (h (E.symm v))
    have hi : (4 : ℕ) • (1 : ZMod (n i)) = 0 := congrFun he i
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hi
    obtain ⟨k, hk, hki⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 2)).mp hi
    have := hn i
    interval_cases k <;> norm_num at hki <;> omega
  let I := {i // n i = 2}
  let J := {i // ¬ n i = 2}
  let s := split (fun i => n i = 2) n
  let a : ((i : I) → ZMod (n i.val)) ≃+ (I → ZMod 2) :=
    AddEquiv.piCongrRight fun i => switch i.property
  let b : ((i : J) → ZMod (n i.val)) ≃+ (J → ZMod 4) :=
    AddEquiv.piCongrRight fun i => switch ((hc i.val).resolve_left i.property)
  exact ⟨Fintype.card I,Fintype.card J,⟨(E.trans s).trans
    ((a.trans (rename (Fintype.equivFin I) 2)).prodCongr
     (b.trans (rename (Fintype.equivFin J) 4)))⟩⟩

#print axioms decompose
end FourSelmer.GroupType

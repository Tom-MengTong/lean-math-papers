import ShaImage
import Mathlib.GroupTheory.FiniteAbelian.Basic

namespace FourSelmer.GroupType
variable {R A : Type} [AddCommGroup R] [AddCommGroup A]

theorem fg_zero [AddGroup.FG R] (h : ∀ x : R, ∃ y : R, (4:ℕ) • y = (2:ℕ) • x) :
    Finite R := by
  classical
  obtain ⟨n,I,_,p,hp,e,⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod R
  cases n with
  | zero =>
    have : Unique (Fin 0 →₀ ℤ) := { uniq := by subsingleton }
    let g := (f.trans AddEquiv.uniqueProd).trans
      (DirectSum.addEquivProd (fun i => ZMod (p i ^ e i)))
    let : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact Finite.of_injective g g.injective
  | succ n =>
    obtain ⟨x,hx⟩ := f.surjective (Finsupp.single 0 1,0)
    obtain ⟨y,hy⟩ := h x
    have he := congrArg f hy
    rw [map_nsmul,map_nsmul,hx] at he
    have hv := congrArg (fun z => z.1 0) he
    simp [Finsupp.smul_apply] at hv
    omega

#print axioms fg_zero

theorem kummer_min [AddGroup.FG R] [Finite A] (k : R →+ A)
    (hk : ∀ x, k x = 0 ↔ ∃ y, (2:ℕ) • y = x)
    (ht : Nat.card {x : R | (2:ℕ) • x = 0} = 4)
    (hi : Nat.card (k '' {x : R | (2:ℕ) • x = 0}) = 4) :
    Nat.card k.range = 4 ↔ Finite R := by
  constructor
  · intro h
    have e : k '' {x : R | (2:ℕ) • x = 0} = (k.range : Set A) := by
      refine Set.eq_of_subset_of_ncard_le (fun _ ⟨x,_,hx⟩ => ⟨x,hx⟩) ?_
      rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,hi]
      exact h.le
    apply fg_zero
    intro x
    obtain ⟨t,ht,he⟩ := (show k x ∈ k '' {x : R | (2:ℕ) • x = 0} from
      e.symm ▸ (show k x ∈ (k.range : Set A) from ⟨x,rfl⟩))
    obtain ⟨y,hy⟩ := (hk (x-t)).mp (by rw [map_sub,he,sub_self])
    change (2:ℕ) • t = 0 at ht
    exact ⟨y,by rw [show (4:ℕ) = 2*2 by decide,mul_smul,hy,nsmul_sub,ht,sub_zero]⟩
  · intro h
    let d : R →+ R := nsmulAddMonoidHom 2
    have he : k.ker = d.range := by ext x; exact hk x
    have hc := AddSubgroup.card_ker_mul_card_range k
    rw [he,← AddSubgroup.card_ker_mul_card_range d,
      show Nat.card d.ker = 4 from ht,mul_comm 4] at hc
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hc
#print axioms kummer_min
end FourSelmer.GroupType

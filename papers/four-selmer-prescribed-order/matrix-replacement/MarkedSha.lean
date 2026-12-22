import PairedBlocks
import PerfectReduction
import Mathlib.Algebra.Module.ZMod

/-! A marked decomposition of Sel₂, evaluated in the given quotient pairing.
The split coordinates are allowed to meet the rational Kummer image. -/
open FourSelmer.Flip FourSelmer.Reduction FourSelmer.Character
noncomputable section
namespace FourSelmer.Chart
variable {H Q X : Type} [AddCommGroup H] [AddCommGroup Q] [AddCommGroup X]
  [Module F X] (D : PerfectQuotient H Q) (i : X →+ H)
  (hi : ∀ x, (2:ℕ) • i x = 0)

def pairing : forms F X := by
  let v (x y : X) := D.B (D.q (i x)) (D.q (i y))
  have kill (x y : X) : (2:ℕ) • v x y = 0 := by
    unfold v
    rw [← map_nsmul,← map_nsmul,hi,map_zero,map_zero]
  let row (x : X) : X →+ F :=
    { toFun := fun y => bit (v x y)
      map_zero' := by simp [v,bit]
      map_add' := by
        intro y z
        change bit (v x (y+z)) = bit (v x y) + bit (v x z)
        rw [← bit_add (kill x y) (kill x z)]
        simp [v] }
  let B : X →+ (X →ₗ[F] F) :=
    { toFun := fun x => AddMonoidHom.toZModLinearMap 2 (row x)
      map_zero' := by
        ext y
        change bit (v 0 y) = 0
        simp [v,bit]
      map_add' := by
        intro x y
        ext z
        change bit (v (x+y) z) = bit (v x z) + bit (v y z)
        rw [← bit_add (kill x z) (kill y z)]
        simp [v] }
  exact ⟨AddMonoidHom.toZModLinearMap 2 B,fun x => (bit_zero _).mpr (D.alt _)⟩

theorem pairing_eval (x y : X) :
    (pairing D i hi).val x y = bit (D.B (D.q (i x)) (D.q (i y))) := rfl

theorem lift_pairing (hs : ∀ y : H, (2:ℕ) • y = 0 → ∃ x, i x = y) (x : X) :
    (∀ y, (pairing D i hi).val x y = 0) ↔ ∃ z, (2:ℕ) • z = i x := by
  simp_rw [pairing_eval,bit_zero]
  rw [← D.radical]
  constructor
  · intro h y hy
    obtain ⟨z,rfl⟩ := hs y hy
    exact h z
  · exact fun h y => h _ (hi y)

variable {S : Type} [AddCommGroup S] {a b : ℕ}

abbrev marked (a b : ℕ) := Vec 2 × Space a b

structure Mark (S H : Type) [AddCommGroup S] [AddCommGroup H]
    (toH : S →+ H) (a b : ℕ) where
  rep : marked a b ≃+ S
  unit : ∀ t, toH (rep (t,0)) = 0

namespace Mark
variable {toH : S →+ H} (M : Mark S H toH a b)

def pure : Space a b →+ H :=
  toH.comp (M.rep.toAddMonoidHom.comp (AddMonoidHom.inr _ _))

theorem factor (t : Vec 2) (x : Space a b) : toH (M.rep (t,x)) = M.pure x := by
  rw [show (t,x) = (t,(0 : Space a b)) + (0,x) by simp, map_add,map_add,M.unit,zero_add]
  rfl

theorem killed (x : Space a b) : (2:ℕ) • M.pure x = 0 := by
  have h : x+x=0 := by ext <;> exact twice _
  rw [two_nsmul,← map_add,h,map_zero]

theorem covers (hs : ∀ y : H, (2:ℕ) • y = 0 → ∃ x, toH x = y) :
    ∀ y : H, (2:ℕ) • y = 0 → ∃ x, M.pure x = y := by
  intro y hy
  obtain ⟨x,rfl⟩ := hs y hy
  obtain ⟨⟨t,w⟩,rfl⟩ := M.rep.surjective x
  exact ⟨w,(M.factor t w).symm⟩

def form : Form a b := pairing D M.pure M.killed

include M in
theorem two_size : Nat.card S = 2^(a+b+2) := by
  rw [← Nat.card_congr M.rep.toEquiv]
  simp only [marked,Space,Vec,F,Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_fin]
  rw [pow_add, pow_add,mul_comm]

theorem lifts_size (hs : ∀ y : H, (2:ℕ) • y = 0 → ∃ x, toH x = y) :
    Nat.card {s : S // ∃ y, (2:ℕ) • y = toH s} =
      4 * Nat.card (radical (M.form D)) := by
  let T := fun x : marked a b => ∀ y, (M.form D).val x.2 y = 0
  let e : {x : marked a b // T x} ≃ {s : S // ∃ y, (2:ℕ) • y = toH s} :=
    Equiv.subtypeEquiv M.rep.toEquiv (fun ⟨t,x⟩ => by
      change (∀ y, (M.form D).val x y = 0) ↔ ∃ y, (2:ℕ) • y = toH (M.rep (t,x))
      rw [M.factor]
      exact lift_pairing D M.pure M.killed (M.covers hs) x)
  let e' : {x : marked a b // T x} ≃ Vec 2 × radical (M.form D) :=
    { toFun := fun x => (x.val.1,⟨x.val.2,x.property⟩)
      invFun := fun x => ⟨(x.1,x.2.val),x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e,Nat.card_congr e',Nat.card_prod]
  simp [Vec,F]

#print axioms pairing_eval
#print axioms lifts_size
end Mark
end FourSelmer.Chart

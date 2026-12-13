import PrimeGaps07998.ThirdTest
import Mathlib.Data.Nat.ModEq

/-!
# Multiplicities of (j,r) at a fixed reduced determinant

The first coordinate runs through all original frequencies. We use
primitivity only after dividing both coordinates by their actual gcd.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Ratios
open Finset

abbrev Pair := ℕ × ℕ

def g (x : Pair) := x.1.gcd x.2
def prim (x : Pair) : Pair := (x.1/g x,x.2/g x)
def det (x y : Pair) : ℤ := (x.1:ℤ)*y.2 - (x.2:ℤ)*y.1
def red (x y : Pair) : ℤ := det (prim x) y
def code (x y : Pair) := y.1 / (prim x).1

variable {x y z : Pair}

theorem g_pos (hx : 0 < x.1) : 0 < g x := Nat.gcd_pos_of_pos_left _ hx
theorem prim_pos (hx : 0 < x.1) : 0 < (prim x).1 :=
  Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)) (g_pos hx)

theorem prim_fst (x : Pair) : (prim x).1 * g x = x.1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
theorem prim_snd (x : Pair) : (prim x).2 * g x = x.2 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem recover (x y : Pair) : det x y = red x y * (g x:ℤ) := by
  have h1 : ((prim x).1:ℤ) * g x = x.1 := by exact_mod_cast prim_fst x
  have h2 : ((prim x).2:ℤ) * g x = x.2 := by exact_mod_cast prim_snd x
  unfold red det
  linear_combination -y.2 * h1 + y.1 * h2

theorem code_unique (hx : 0 < x.1) (he : red x y = red x z)
    (hh : code x y = code x z) : y = z := by
  have hcop : (prim x).1.Coprime (prim x).2 := Nat.coprime_div_gcd_div_gcd (g_pos hx)
  have hm : (prim x).2 * y.1 ≡ (prim x).2 * z.1 [MOD (prim x).1] := by
    rw [Nat.modEq_iff_dvd]
    refine ⟨(z.2:ℤ)-y.2,?_⟩
    push_cast
    unfold red det at he
    linear_combination he
  have hr : y.1 % (prim x).1 = z.1 % (prim x).1 :=
    Nat.ModEq.cancel_left_of_coprime hcop hm
  have h1 : y.1 = z.1 := by
    unfold code at hh
    have hs := Nat.mod_add_div y.1 (prim x).1
    rwa [hr,hh,Nat.mod_add_div,eq_comm] at hs
  have h2 : y.2 = z.2 := by
    apply Nat.eq_of_mul_eq_mul_left (prim_pos hx)
    unfold red det at he
    rw [h1] at he
    have hmul := sub_left_inj.mp he
    exact_mod_cast hmul
  exact Prod.ext h1 h2

theorem code_le (hx : 0 < x.1) (hy : y.1 ≤ 2 * x.1) :
    code x y ≤ 2 * g x := by
  apply le_of_mul_le_mul_right _ (prim_pos hx)
  refine (Nat.div_mul_le_self _ _).trans (hy.trans_eq ?_)
  rw [mul_assoc,mul_comm (g x),prim_fst]

theorem red_card (hx : 0 < x.1) (U : Finset Pair) (hy : ∀ y ∈ U, y.1 ≤ 2*x.1) (t : ℤ) :
    (U.filter (fun y => red x y = t)).card ≤ 3 * g x := by
  have hsub : Set.MapsTo (code x) (↑(U.filter (fun y => red x y = t)) : Set Pair)
      (↑(range (2*g x+1)) : Set ℕ) :=
    fun y h => mem_range.mpr (Nat.lt_succ_of_le (code_le hx (hy y (mem_filter.mp h).1)))
  have hinj : Set.InjOn (code x) (↑(U.filter (fun y => red x y = t)) : Set Pair) :=
    fun _ h _ k e => code_unique hx ((mem_filter.mp h).2.trans (mem_filter.mp k).2.symm) e
  refine (card_le_card_of_injOn _ hsub hinj).trans ?_
  rw [card_range]
  have := g_pos hx
  omega

end PrimeGaps.Ratios

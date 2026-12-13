import PrimeGaps07998.Adjoin
import PrimeGaps07998.OrderedProduct

/-! A word of short Möbius and unrestricted unit or logarithm factors is evaluated against every test supported below its product cutoff. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Truncated
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {L c C t y z : ℝ} {T m n : ℕ} {a b : AF}

structure Slot (L : ℝ) (S : Finset ℕ) (v : ℕ → ℝ) : Prop where
  positive : ∀ i ∈ S, 0 < i
  bounded : ∀ i ∈ S, (i:ℝ) ≤ p L 2
  small : ∀ i ∈ S, |v i| ≤ HB.B L
  openable : ∀ i ∈ S, p L 0.21 < i → Connected S ∧ OpenWeight v

def Single (L : ℝ) (T : ℕ) (a : AF) :=
  ∃ S : Finset ℕ, ∃ v : ℕ → ℝ, Slot L S v ∧
    ∀ g : ℕ → ℝ, (∑ m ∈ Icc 1 T, a m * g m) = ∑ m ∈ S, v m * g m

def Represents (L : ℝ) (T n : ℕ) (a : AF) :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : Sets ι) (f : Weights ι),
    Fintype.card ι ≤ n ∧ (∀ i, Slot L (A i) (f i)) ∧
    ∀ g : ℕ → ℝ, Inside T g → (∑ m ∈ Icc 1 T, a m * g m) =
      ∑ x ∈ full A, wtAt univ f x * g (prodAt univ x)

theorem Single.seed (u : Single L T a) : Represents L T 1 a := by
  obtain ⟨S,v,hs,he⟩ := u
  refine ⟨Unit,inferInstance,inferInstance,fun _ => S,fun _ => v,
    by simp,fun _ => hs,fun g _ => ?_⟩
  rw [he]
  refine sum_bij' (fun m _ _ => m) (fun x _ => x ()) (fun m hm => mem_full.mpr fun _ => hm)
    (fun _ hx => mem_full.mp hx ()) (fun _ _ => rfl) ?_ ?_
  · intro x _
    funext i
    cases i; rfl
  intro m _
  simp [wtAt,prodAt]

theorem Represents.relax (u : Represents L T n a) (hn : n ≤ m) : Represents L T m a := by
  obtain ⟨ι,fi,de,A,f,hd,hf,hg⟩ := u
  exact ⟨ι,fi,de,A,f,hd.trans hn,hf,hg⟩

theorem Single.prepend (u : Single L T a) (v : Represents L T n b) :
    Represents L T (n+1) (a*b) := by
  obtain ⟨S,w,hs,he⟩ := u
  obtain ⟨ι,fi,de,A,f,hd,hf,hg⟩ := v
  refine ⟨Option ι,inferInstance,inferInstance,addCoord S A,addCoord w f,?_,?_,?_⟩
  · rw [Fintype.card_option];omega
  · rintro (_|i)
    · exact hs
    · exact hf i
  intro g hh
  rw [convolve hh,he,adjoin_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [hg _ (inside_mul hh (hs.positive _ hm)),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [adjoin_prod,adjoin_weight,mul_assoc]

end PrimeGaps.HB

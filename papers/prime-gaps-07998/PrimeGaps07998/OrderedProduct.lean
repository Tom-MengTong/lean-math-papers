import PrimeGaps07998.Collect
import PrimeGaps07998.Truncated

/-! Expansion against an arbitrary test vanishing above T. The two factors are ordered, even when the product has repeated primes. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

open Truncated

def Inside (T : ℕ) (g : ℕ → ℝ) : Prop := ∀ k, T < k → g k = 0

theorem inside_mul {T m : ℕ} {g : ℕ → ℝ} (h : Inside T g) (hm : 0 < m) :
    Inside T (fun n => g (m*n)) :=
  fun _ hn => h _ (hn.trans_le (Nat.le_mul_of_pos_left _ hm))

theorem rectangle_fiber {T k : ℕ} (hk : k ∈ Icc 1 T) :
    (((Icc 1 T) ×ˢ (Icc 1 T)).filter fun a => a.1*a.2 = k) = k.divisorsAntidiagonal := by
  have hp : 0 < k := (mem_Icc.mp hk).1
  ext ⟨m,n⟩
  simp only [mem_filter,mem_product,mem_Icc,Nat.mem_divisorsAntidiagonal]
  constructor
  · exact fun e => ⟨e.2,hp.ne'⟩
  rintro ⟨he,_⟩
  have h₁ : 0 < m := Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at he;omega)
  have h₂ : 0 < n := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at he;omega)
  have hu := (mem_Icc.mp hk).2
  exact ⟨⟨⟨h₁,(Nat.le_mul_of_pos_right m h₂).trans (he.trans_le hu)⟩,
    ⟨h₂,(Nat.le_mul_of_pos_left n h₁).trans (he.trans_le hu)⟩⟩,he⟩

theorem convolve {T : ℕ} {g : ℕ → ℝ} (h : Inside T g) (a b : AF) :
    (∑ k ∈ Icc 1 T, (a*b) k * g k) =
      ∑ m ∈ Icc 1 T, a m * ∑ n ∈ Icc 1 T, b n * g (m*n) := by
  let S := (Icc 1 T) ×ˢ (Icc 1 T)
  let j : ℕ × ℕ → ℕ := fun u => u.1*u.2
  let f : ℕ × ℕ → ℝ := fun u => a u.1 * b u.2
  let R := S.filter fun u => j u ≤ T
  have hm : ∀ x ∈ R, j x ∈ Icc 1 T := by
    intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := mem_product.mp hs
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp h₁).1 (mem_Icc.mp h₂).1,he⟩
  have hf (k) (hk : k ∈ Icc 1 T) : (a*b) k = collect R j f k := by
    have hh : (R.filter fun u => j u = k) = k.divisorsAntidiagonal := by
      rw [← rectangle_fiber hk]
      ext u
      change u ∈ (R.filter fun v => j v = k) ↔ u ∈ S.filter fun v => j v = k
      simp only [R,mem_filter]
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.trans_le (mem_Icc.mp hk).2⟩,e.2⟩⟩
    rw [ArithmeticFunction.mul_apply,collect,hh]
  calc
    _ = ∑ u ∈ R, f u*g (j u) := by
      rw [reindex hm]
      exact sum_congr rfl fun k hk => by rw [hf k hk]
    _ = ∑ u ∈ S, f u*g (j u) := by
      refine sum_subset (filter_subset ..) fun u hu hr => ?_
      have ht : T < j u := lt_of_not_ge (fun e => hr (mem_filter.mpr ⟨hu,e⟩))
      rw [h _ ht,mul_zero]
    _ = _ := by
      simp only [S,f,j,sum_product,mul_sum,mul_assoc]

end PrimeGaps.HB

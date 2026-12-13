import PrimeGaps07998.UniformBlock

/-!
# Rectangles without artificial divisibility assumptions

Any fixed row condition or column condition can be placed in the weights.
Coprimality couples the two coordinates and is dealt with separately.
-/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Fejer
open Ratios Real Finset

structure Ends (L Y Z : ℝ) : Prop where
  large : 4 ≤ L
  low : exp L^2/2 ≤ Y
  order : Y ≤ Z
  high : Z ≤ 2*exp L^2
  length : Z-Y ≤ exp L

variable {A R U M A' R' L u Y Z B D : ℝ} {N Q : ℕ} {W V : ℕ → ℂ}

theorem smaller (hs : Size A R U M) (ha : 0 ≤ A') (hr : 0 ≤ R') (ha' : A' ≤ A)
    (hr' : R' ≤ R) : Size A' R' U M := by
  have ha0 := ha.trans ha'
  refine ⟨hs.one,(mul_le_mul_of_nonneg_left ha' (by positivity)).trans hs.first,?_⟩
  refine le_trans ?_ hs.second
  gcongr

def each (Y Z : ℝ) (W V : ℕ → ℂ) (n r : ℕ) :=
  W n * V r * (Sharp.saw (Y/(n*r)) (Z/(n*r)):ℂ)

def rectangle (Y Z : ℝ) (W V : ℕ → ℂ) (N Q : ℕ) :=
  ∑ n ∈ Icc 1 N, ∑ r ∈ Icc 1 Q, each Y Z W V n r

theorem natural_eq (Y Z : ℝ) (W V : ℕ → ℂ) (K t : ℕ) (s : Finset ℕ) :
    (∑ n ∈ Icc K t, ∑ r ∈ s, each Y Z W V n r) =
    floors Y Z (fun n => W n.toNat) V K t s := by
  rw [floors,sum_product]
  refine sum_bij' (fun n _ => (n:ℤ)) (fun n _ => n.toNat) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_Icc,Int.ofNat_le];exact fun _ h => h
  · intro n hn
    rw [mem_Icc] at hn ⊢
    omega
  · exact fun _ _ => Int.toNat_natCast _
  · intro n hn
    exact Int.toNat_of_nonneg (by have := (mem_Icc.mp hn).1;omega)
  · intro n _
    simp only [each,Int.toNat_natCast,Int.cast_natCast]

theorem nat_span {K t S v : ℕ} (hk : 0 < K) (ht : t < 2*K) (hw : v < 2*S) :
    ∀ x ∈ Icc (K:ℤ) t ×ˢ Icc S v, product x ∈ span (K*S) := by
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_product.mp hx).1
  obtain ⟨hl',hu'⟩ := mem_Icc.mp (mem_product.mp hx).2
  rw [mem_span,product,Int.cast_mul,Int.cast_natCast]
  constructor
  · exact mul_le_mul (by exact_mod_cast hl) (by exact_mod_cast hl') (by positivity)
      (by exact_mod_cast (show 0 ≤ x.1 by omega))
  · have hp : 0 < (2*K:ℕ) := by omega
    have he : t*v < 4*(K*S) := by
      calc
        _ ≤ 2*K*v := Nat.mul_le_mul_right v ht.le
        _ < 2*K*(2*S) := Nat.mul_lt_mul_of_pos_left hw hp
        _ = _ := by ring
    have htip : (x.1:ℝ)*x.2 ≤ (t:ℝ)*v :=
      mul_le_mul (by exact_mod_cast hu) (by exact_mod_cast hu') (by positivity) (by positivity)
    exact (add_le_add_left htip 1).trans (by exact_mod_cast he)

theorem nat_block (h : Ends L Y Z) (hu : u ≤ 1/400) (hs : Size A R (exp (u*L)) (exp L))
    (hn : (N:ℝ) ≤ A) (hq : (Q:ℝ) ≤ R)
    (hb : 0 ≤ B) (hd : 0 ≤ D)
    (hv : ∀ r ∈ Icc 1 Q, ‖V r‖ ≤ B) (hw : ∀ n ∈ Icc 1 N, ‖W n‖ ≤ D)
    {K t S v : ℕ} (hk : 0 < K) (hkt : K ≤ t) (ht : t < 2*K) (htn : t ≤ N)
    (hS : 0 < S) (hsv : S ≤ v) (hvr : v < 2*S) (hvq : v ≤ Q) :
    ‖∑ n ∈ Icc K t, ∑ r ∈ Icc S v, each Y Z W V n r‖ ≤ B*D*uniform L u := by
  have hK : (K:ℝ) ≤ A := (Nat.cast_le.mpr (hkt.trans htn)).trans hn
  have hR : (S:ℝ) ≤ R := (Nat.cast_le.mpr (hsv.trans hvq)).trans hq
  have row : Row K K t := ⟨by exact_mod_cast hk,by simp,by exact_mod_cast ht.le,
    by exact_mod_cast hkt⟩
  have side : Side (Icc S v) S := by
    refine ⟨by exact_mod_cast hS,fun r hr => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.trans hvr.le⟩
  rw [natural_eq]
  refine uniform_block side row h.large h.low h.order h.high h.length hu
    (smaller hs (by positivity) (by positivity) hK hR) hb hd ?_ ?_ (nat_span hk ht hvr)
  · intro r hr
    apply hv
    simp only [mem_Icc] at hr ⊢
    omega
  · intro n hn'
    apply hw
    rw [mem_Icc] at hn' ⊢
    omega

end PrimeGaps.Fejer

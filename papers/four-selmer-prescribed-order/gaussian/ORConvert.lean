import ORTest
open Finset Real FourSelmer.Signs FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.GivenRank

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {h m : ℕ} {A ξ : ℝ}

def joint (r : ℕ) (a : I → ℝ) (x : I → Row) (U : Set ℕ) :=
  ∑ i, if (x i).r=r ∧ (x i).j ∈ U then a i else 0

lemma convert_test (r : ℕ) (a : I → ℝ) (x : I → Row) (U : Set ℕ) :
    ∑ i, (a i:ℂ)*test r U (x i).r (2^(x i).j) = (joint r a x U:ℂ) := by
  rw [joint,Complex.ofReal_sum]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [test,Nat.log_pow (by decide : 1 < 2)]
  split <;> simp

lemma convert_model (H : Interior A h) (hx : centralOrder A h m) (T : Short h b t)
    (U : Set ℕ) :
    ∑ i, (b i:ℂ)*target h (t i) (test (2*m) U) = ((anchor h m b t * kernel (2*m) U:ℝ):ℂ) := by
  rw [anchor,sum_mul,Complex.ofReal_sum]
  have hr : 0 < 2*m := by have := (H.range hx).2;have := H.pos;omega
  refine sum_congr rfl (fun i _ => ?_)
  have w := (H.upper hx (T.lower i) (T.upper i)).trans (show 2*h+span A h ≤ 4*h by
    have := H.fits;omega)
  rw [binom_value hr (T.lower i) w,mul_assoc,Complex.ofReal_mul (b i)]

lemma rank_transfer (H : Interior A h) (hx : centralOrder A h m) (T : Short h b t)
    (hn : Near h a x b t ξ) (U : Set ℕ) :
    |joint (2*m) a x U-anchor h m b t*kernel (2*m) U| ≤ ξ := by
  have e := hn (test (2*m) U) (bounded _ _)
  rw [convert_test,convert_model H hx T,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at e
  exact e

#print axioms rank_transfer
end FourSelmer.GivenRank

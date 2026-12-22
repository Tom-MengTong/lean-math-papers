import BinomWindow
import NGSavings

/-! Average the shifted density before replacing it by the unshifted one. -/
open Real Finset FourSelmer.Signs
noncomputable section
namespace FourSelmer.Gaussian
variable {B : Type} [Fintype B] {b : B → ℝ} {t : B → ℕ}
  {h m : ℕ} {A : ℝ}

def shiftedMain (h m : ℕ) (b : B → ℝ) (t : B → ℕ) :=
  ∑ i, b i * density h ((2*m+t i-1:ℕ):ℝ)

structure Short (h : ℕ) (b : B → ℝ) (t : B → ℕ) : Prop where
  pos : ∀ i, 0 ≤ b i
  sum : ∑ i, b i = 1
  lower : ∀ i, 1 ≤ t i
  upper : ∀ i, (t i:ℝ) ≤ log h^2

lemma means {f g : B → ℝ} {δ : ℝ} (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1)
    (e : ∀ i, |f i-g i| ≤ δ) :
    |(∑ i, b i*f i)- ∑ i, b i*g i| ≤ δ := by
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (show ∑ i, b i * δ ≤ δ by rw [←sum_mul,hs,one_mul]))
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sub,abs_mul,abs_of_nonneg (hb i)]
  exact mul_le_mul_of_nonneg_left (e i) (hb i)

theorem shifted_error (H : Interior A h) (hx : centralOrder A h m) (T : Short h b t) :
    |shiftedMain h m b t-density h (2*m)| ≤ 2*((A+1)*rate h)*density h (2*m) := by
  have e := means (f:=fun i => density h ((2*m+t i-1:ℕ):ℝ)) (g:=fun _ => density h (2*m))
    T.pos T.sum (fun i => (move H.toLarge hx
      (shifted_band H.toLarge hx (T.lower i) (T.upper i)).1
      (by rw [←mul_assoc]; exact H.acc)).1)
  rwa [← sum_mul,T.sum,one_mul] at e

theorem anchor_error (H : Interior A h) (hx : centralOrder A h m) (T : Short h b t) :
    |anchor h m b t-shiftedMain h m b t| ≤ 4*coeff (A+1)*scale h*density h (2*m) := by
  refine means T.pos T.sum fun i => ?_
  obtain ⟨w,y⟩ := shifted_band H.toLarge hx (T.lower i) (T.upper i)
  have a := (move H.toLarge hx w (by rw [←mul_assoc]; exact H.acc)).2
  have u := coeff_pos (A+1)
  have v := H.sp
  exact (band H.toLarge y H.band_room H.approx).trans
    ((mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(coeff (A+1)*scale h) by positivity)).trans_eq
      (by ring))

def shiftCost (A : ℝ) := 4*coeff (A+1) + 2*(A+1)

theorem anchor_main (H : Interior A h) (hx : centralOrder A h m) (T : Short h b t) :
    |anchor h m b t-density h (2*m)| ≤ shiftCost A * rate h*density h (2*m) := by
  have a := (abs_sub_le _ _ _).trans
    (add_le_add (anchor_error H hx T) (shifted_error H hx T))
  have z := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left H.sc (mul_pos (by norm_num : (0:ℝ)<4) (coeff_pos (A+1))).le)
    (density_pos H.pos (2*m)).le
  rw [shiftCost]
  exact a.trans (by linarith only [z])

#print axioms shifted_error
#print axioms anchor_main
end FourSelmer.Gaussian

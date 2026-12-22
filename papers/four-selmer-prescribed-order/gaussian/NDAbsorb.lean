import NDLabels
open Real Finset Filter
noncomputable section
namespace FourSelmer.Gaussian

variable {h n u : ℕ} {κ A X : ℝ}

lemma saving_shift (hh : 0 < h) (a b : ℕ) :
    saving h (a+b)*(h:ℝ)^b = saving h a := by
  rw [saving,saving,pow_add]
  field_simp

lemma saving_mul (h a b : ℕ) : saving h (a+b) = saving h a * saving h b := by
  rw [saving,saving,saving,pow_add,one_div,one_div,one_div,mul_inv]

lemma saving_le (hh : 0 < h) (n : ℕ) : saving h n ≤ 1 :=
  (saving_down hh (Nat.zero_le n)).trans_eq (by simp [saving])

theorem few_labels (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      ∀ (B P : Finset ℕ) (l k : ℤ), AffineSample B P l k A X →
        ((badLabels h P (labels l k)).card:ℝ) ≤ saving h n * P.card := by
  have t := height_tends hk
  filter_upwards [eventually_ge_atTop (A+1),t.eventually (eventually_ge_atTop (1:ℕ)),
    t.eventually (logSquare_saving (n+5)),(tendsto_natCast_atTop_atTop.comp t).eventually
      (eventually_ge_atTop (overhead κ A))] with X hx hh z e h B P l k a
  have l := height_loss hk hu hA hx hh a
  change overhead κ A ≤ h at e
  have p : 0 < (h:ℝ) := by exact_mod_cast hh
  have g := l.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity))
  rw [← le_div_iff₀ (by positivity : 0 < (2:ℝ)^⌊log h^2⌋₊),div_eq_mul_inv,←inv_pow] at g
  refine g.trans ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq ?_)
  rw [show (h:ℝ)*h^4*P.card*saving h (n+5) = saving h (n+5)*h^5*P.card by ring,
    saving_shift hh]

theorem label_pos {B P : Finset ℕ} {l k : ℤ}
    (hx : A < X) (_a : AffineSample B P l k A X) (hA : 1 ≤ A)
    (low : ∀ p ∈ P, X ≤ A*affineValue l k p) :
    ∀ p ∈ P, 1 ≤ labels l k p := by
  intro p hp
  have hn : 1 < affineValue l k p := by
    by_contra! j
    have e : (affineValue l k p:ℝ) ≤ 1 := by exact_mod_cast j
    linarith [low p hp,mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ A)]
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd hn.ne'
  exact card_pos.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨hq,d,by omega⟩⟩

#print axioms few_labels
#print axioms label_pos
end FourSelmer.Gaussian

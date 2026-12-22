import NGResult
import WindowType

/-! Conditioning on group order. Here the model labels are logarithmically
bounded. A separate truncation handles arbitrary labels with a small tail. -/
open Real Finset FourSelmer.Signs FourSelmer.Flip FourSelmer.Sample
noncomputable section
namespace FourSelmer.Gaussian

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {A ξ S : ℝ} {h m : ℕ}

def Near (h : ℕ) (a : I → ℝ) (x : I → Row) (b : B → ℝ) (t : B → ℕ) (ξ : ℝ) :=
  ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
    ‖(∑ i, (a i:ℂ)*u (x i).r (2^(x i).j)) - ∑ i, (b i:ℂ)*target h (t i) u‖ ≤ ξ

lemma mass_errors (H : Accurate A h) (hx : centralOrder A h m)
    (T : Short h b t) (hy : |shiftedMain h m b t-S| ≤ saving h (goal A))
    {s : ℝ} (he : |s-2*anchor h m b t| ≤ cap A*scale h*density h (2*m)) :
    |s-2*density h (2*m)| ≤ cost A*rate h*density h (2*m) ∧
    |s-2*S| ≤ (cost A+2)*scale h*density h (2*m) := by
  have p := density_pos H.pos (2*m)
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H.sc (cap_pos H.nna).le) p.le
  have e := abs_le.mp he
  constructor
  · have k := abs_le.mp (anchor_main H.toInterior hx T)
    rw [cost,abs_le];constructor <;> linarith only [k.1,k.2,u,e.1,e.2]
  · have k := abs_le.mp (anchor_error H.toInterior hx T)
    have q := abs_le.mp (hy.trans (below_scale H.toLarge hx))
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 8*coeff (A+1)+cap A ≤ cost A by rw [cost,shiftCost];linarith [H.nna])
      H.sp.le) p.le
    rw [abs_le];constructor <;> linarith only [q.1,q.2,k.1,k.2,z,e.1,e.2]

theorem condition_short (H : Accurate A h) (hx : centralOrder A h m)
    (T : Short h b t) (hy : |shiftedMain h m b t-S| ≤ saving h (goal A))
    (hv : ∀ i, (x i).valid) (hn : Near h a x b t ξ) (he : ξ ≤ 3*saving h (goal A)) :
    Result A h m a x S := by
  have p := density_pos H.pos (2*m)
  obtain ⟨e,hl⟩ := control H hx T he
  have r := control_ratio H p e hl
  have i := H.range hx
  obtain ⟨d,u,w,y,z⟩ := window_type hv T.lower hn H.cut.1
    (show cutoff h ≤ 2*m by omega) T.pos T.sum.le H.pos H.fits i.1
    (fun j => H.upper hx (T.lower j) (T.upper j)) H.steps
    (by exact sub_pos.mp (p.trans_le hl))
  obtain ⟨d₁,d₂⟩ := mass_errors H hx T hy (d.trans e)
  exact ⟨u,d₁,d₂,w,y.trans r,z.trans r,rank_error H u p d₁ (z.trans r)⟩

#print axioms condition_short
end FourSelmer.Gaussian

import ArithmeticOrder
import BinomWindow
import MeanSlice
open FourSelmer.Signs FourSelmer.Flip FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Sample

theorem window_type {A B : Type} [Fintype A] [Fintype B]
    {x : A → Row} (hx : ∀ i, (x i).valid)
    {h m N : ℕ} {a : A → ℝ} {b : B → ℝ} {t : B → ℕ} (ht₁ : ∀ i, 1 ≤ t i)
    {D : ℕ} {ξ : ℝ}
    (ht : ∀ u : ℕ → ℕ → ℂ, (∀ r n, ‖u r n‖ ≤ 1) →
      ‖(∑ i, (a i:ℂ)*u (x i).r (2^(x i).j)) - ∑ i, (b i:ℂ)*target h (t i) u‖ ≤ ξ)
    (hn : 3 ≤ N) (hm : N ≤ 2*m) (hb : ∀ i, 0 ≤ b i) (hb' : ∑ i, b i ≤ 1)
    (hh : 0 < h) (hd : D ≤ h)
    (lo : 2*h+N ≤ 2*m+D) (hi : ∀ i, 2*m+t i-1 ≤ 2*h+D)
    (he : 2*N*drift h D ≤ 1)
    (hsmall : ξ + sliceError m N (2*(2*drift h D*anchor h m b t)) < 2*anchor h m b t) :
    let g := anchor h m b t
    let δ := 2*(2*drift h D*g)
    let s := ∑ i, if (x i).order = 4^(m+1) then a i else 0
    let ε := ξ + sliceError m N δ
    |s-2*g| ≤ ε ∧ 0 < s ∧
    Summable (fun j => |hist m a x j/s - mu j|) ∧
    (∑' j, |hist m a x j/s - mu j|) ≤ 2*ε/(2*g-ε) ∧
    |rankMass m a x/s - rho/2| ≤ 2*ε/(2*g-ε) := by
  have hg' : testGap a (fun i => (x i).r) (fun i => (x i).j) (weight h b) (draw h t) ξ := by
    intro u hu
    rw [target_sum]
    exact ht u hu
  have hw (i : B × Fin (4*h+1)) : 0 ≤ weight h b i :=
    mul_nonneg (hb _) (by unfold prob; positivity)
  let g := anchor h m b t
  let δ := 2*drift h D*g
  have hw' (j : ℕ) : expected m (weight h b) (draw h t) j ∈ Set.Icc (0:ℝ) 1 := by
    unfold expected
    have hh' := (weight_sum h b).le.trans hb'
    refine ⟨Finset.sum_nonneg (fun i _ => ?_), le_trans (Finset.sum_le_sum (fun i _ => ?_)) hh'⟩
    · split <;> simp [hw]
    · split <;> simp [hw]
  have hg : g ∈ Set.Icc (0:ℝ) 1 := by
    have hv := hw' 0
    rw [shifted_weight h m 0 (by omega) b t ht₁,Nat.sub_zero] at hv
    exact hv
  have hv (j : ℕ) (hj : j < N) : |expected m (weight h b) (draw h t) j - g| ≤ j*δ := by
    rw [shifted_weight h m j (by omega) b t ht₁]
    exact (local_window hb ht₁ hh hd hm lo hi he j hj.le).trans_eq (by unfold δ g; ring)
  have hδ : 0 ≤ δ := mul_nonneg (mul_nonneg (by norm_num) (drift_nonneg _ _)) hg.1
  obtain ⟨hs,hs'⟩ := mean_slice hn hm hw' hg hδ hv
  obtain ⟨hu,hu'⟩ := test_to_slice m hg'
  have ha := hu.hasSum.add hs.hasSum
  let p := observed m a (fun i => (x i).r) (fun i => (x i).j)
  have htri (j : ℕ) := abs_sub_le (p j) (slice m (expected m (weight h b) (draw h t)) j)
    (2*g*mu j)
  have hsum := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) htri ha.summable
  have ht' := normalize_slice p hsum ((hsum.tsum_le_tsum htri ha.summable).trans
    (ha.tsum_eq.le.trans (add_le_add hu' hs'))) hsmall
  unfold p at ht'
  rw [←hist_eq m a x hx] at ht'
  dsimp only at ht' ⊢
  rw [hist_sum] at ht'
  obtain ⟨_,hmass,hpos,hs,he⟩ := ht'
  refine ⟨hmass,hpos,hs,he,?_⟩
  have hv := hs.le_tsum 0 (fun j _ => abs_nonneg _)
  rw [mass_at_zero m a x hx,elementary_mass.1] at hv
  exact hv.trans he
#print axioms window_type
end FourSelmer.Sample

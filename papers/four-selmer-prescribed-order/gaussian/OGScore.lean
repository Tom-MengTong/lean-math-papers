import OGAverage
open Real Finset FourSelmer.Flip FourSelmer.Signs FourSelmer.Sample
open FourSelmer.Gaussian FourSelmer.GroupType
noncomputable section
open scoped Classical
namespace FourSelmer.Central

def event (h : ℕ) (x : Row) : Prop :=
  inside h x.r ∧ x.rank=0 ∧ Nonempty (primary x.Sha ≃+ (Fin x.r → F))

def score (h r n : ℕ) : ℂ := if inside h r ∧ n = 1 then 1 else 0

lemma unit_score (h r n : ℕ) : ‖score h r n‖ ≤ 1 := by
  unfold score
  split <;> simp

lemma event_iff (h : ℕ) (x : Row) (hv : x.valid) :
    event h x ↔ inside h x.r ∧ 2^x.j=(1:ℕ) := by
  rw [event,←(x.identify hv).2.2,Nat.pow_eq_one]
  simp

lemma model_score (h r : ℕ) :
    TestLaw.model r (score h r) = (cell h r:ℂ) := by
  by_cases g : inside h r
  · simp [TestLaw.model,score,g,cell]
  · simp [TestLaw.model,score,g,cell]

lemma target_score (h t : ℕ) : target h t (score h) = (expect h t:ℂ) := by
  simp only [target,test,model_score,expect,Complex.ofReal_sum,Complex.ofReal_mul]

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {h : ℕ} {ξ : ℝ}

def population (h : ℕ) (a : I → ℝ) (x : I → Row) : ℝ :=
  ∑ i, if event h (x i) then a i else 0

lemma score_transfer (hv : ∀ i, (x i).valid) (H : Near h a x b t ξ) :
    |population h a x - ∑ i, b i * expect h (t i)| ≤ ξ := by
  have e : ∑ i, (a i:ℂ)*score h (x i).r (2^(x i).j) = (population h a x:ℂ) := by
    rw [population,Complex.ofReal_sum]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [score,event_iff _ _ (hv i)]
    split <;> simp
  have w := H (score h) (unit_score _)
  rw [e] at w
  simp only [target_score,←Complex.ofReal_mul,←Complex.ofReal_sum,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at w
  exact w

#print axioms score_transfer
end FourSelmer.Central

import PrimeGaps07998.FineAxis
import PrimeGaps07998.FrameTotal

/-! Restricting coordinates by logarithmic mesh preserves the original admissibility and makes every subproduct tight. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.HB
open Real Finset Free Sharp

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Sets ι} {G : Finset ι} {f : Weights ι} {w : ι → ℝ}
  {L t c C d y z : ℝ} {x : Tuple ι}

def box (A : Sets ι) (j : Tuple ι) : Sets ι := fun i => (A i).filter fun n => batch n = j i
def idAt (x : Tuple ι) : Tuple ι := fun i => batch (x i)
def left (L : ℝ) (j : Tuple ι) : ι → ℝ := fun i => level L (j i)

theorem box_full (A : Sets ι) (j : Tuple ι) :
    (full A).filter (fun x => idAt x = j) = full (box A j) := by
  ext x
  simp only [mem_filter,mem_full,box,funext_iff,idAt,forall_and]

theorem Profile.restrict (u : Profile L t A G f) (j : Tuple ι) :
    Profile L t (box A j) G f := by
  refine ⟨u.dim,fun i m hm => u.pos i m (mem_filter.mp hm).1,
    fun i m hm => u.small i m (mem_filter.mp hm).1,?_,?_⟩
  · intro i hi m hm h₁
    obtain ⟨hs,hw⟩ := u.opened i hi m (mem_filter.mp hm).1 h₁
    exact ⟨hs.fiber batch_mono _,hw⟩
  · obtain ⟨a,b,hab,hg,hq⟩ := u.first
    refine ⟨a,b,hab,hg,fun x hx => hq x ?_⟩
    rw [← box_full] at hx
    exact (mem_filter.mp hx).1

theorem Profile.sizes (u : Profile L t A G f) (hl : 0 < L) (j : Tuple ι) :
    Lengths L (box A j) (left L j) := by
  have he (i) (n) (hn : n ∈ box A j i) :
      p L (left L j i) ≤ n ∧ (n:ℝ) ≤ p L (left L j i)*mesh :=
    level_interval hl (u.pos i n (mem_filter.mp hn).1) (mem_filter.mp hn).2
  refine ⟨fun _ => level_nonneg hl _,?_,?_⟩
  · intro i n hn
    obtain ⟨h₁,h₂⟩ := he i n hn
    have h₃ : mesh ≤ 3/2 := by simpa using mesh_bound (n:=1) (by decide)
    exact ⟨h₁,h₂.trans ((mul_le_mul_of_nonneg_left h₃ (Free.pos _ _).le).trans_eq
      (mul_comm ..))⟩
  · intro I a ha
    rw [prodAt,Nat.cast_prod,← prod_power]
    constructor
    · exact prod_le_prod₀ (fun _ _ => (Free.pos _ _).le) (fun i hi => (he i _ (ha i hi)).1)
    refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
      (fun i hi => (he i _ (ha i hi)).2)).trans ?_
    rw [prod_mul_distrib,prod_const,prod_power,mul_comm]
    exact mul_le_mul_of_nonneg_right (mesh_bound ((card_le_univ I).trans u.dim)) (Free.pos _ _).le

end PrimeGaps.HB

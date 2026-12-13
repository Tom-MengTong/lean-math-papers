import PrimeGaps07998.OrientMain
import PrimeGaps07998.WindowMask

/-! For a genuine target mask T, compare g(kp) with the actual jump
column. The discrepancy is on multiples of p, with the original mass. -/
noncomputable section
namespace PrimeGaps.Mesh
open Finset Pair Radical LocalMass

variable {K p : ℕ} {L l r u v : ℝ} {S T : Finset ℕ}

theorem jump_correction (ht : T ⊆ ids K) (p : ℕ) (L : ℝ) (f : Column) :
    diag K L f (jump K p (flag T)) - diag K L f (run p (flag T)) =
    charged K L f (flag T) p - charged K L f (run p (flag T)) p := by
  simp only [Pair.diag,charged,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hd : p ∣ k
  · simp [jump,hd]
  by_cases he : k*p ≤ K
  · simp [jump,hd,he,run]
  have ho : k*p ∉ T := fun h => he (mem_Icc.mp (ht h)).2
  simp [jump,hd,he,run,flag,ho]

theorem run_flag_small (K p : ℕ) (T : Finset ℕ) : Small K (run p (flag T)) := by
  intro k _
  unfold run flag
  split <;> norm_num

def drift (K p : ℕ) (L : ℝ) (S T : Finset ℕ) :=
  diag K L (flag S) (flag T) - diag K L (flag S) (run p (flag T))

theorem change_drift (hL : 100 ≤ L) (hK : Real.log K ≤ L) (hp : p.Prime)
    (S : Finset ℕ) (ht : T ⊆ ids K) :
    |linkWeight L p * (diag K L (flag S) (flag T) - diag K L (flag S) (jump K p (flag T))) -
      primeWeight L p * drift K p L S T| ≤ 8 * charge p / L := by
  have hl : 0 < L := by linarith
  have hi := linkWeight_nonneg hl.le p
  have hs := flag_small K S
  have hg := flag_small K T
  have hr := run_flag_small K p T
  have h0 : |drift K p L S T| ≤ 4 :=
    (abs_sub _ _).trans ((add_le_add (diag_bound hL hK hs hg)
      (diag_bound hL hK hs hr)).trans (by norm_num))
  obtain ⟨h1,h2⟩ := prime_change hl hp
  refine (abs_sub_le _ (linkWeight L p * drift K p L S T) _).trans ?_
  have he : |diag K L (flag S) (jump K p (flag T)) - diag K L (flag S) (run p (flag T))| ≤
      2/p + 2/p := by
    rw [jump_correction ht]
    exact (abs_sub _ _).trans (add_le_add (charged_bound hL hK hs hg hp)
      (charged_bound hL hK hs hr hp))
  rw [← mul_sub,show diag K L (flag S) (flag T) - diag K L (flag S) (jump K p (flag T)) -
      drift K p L S T = -(diag K L (flag S) (jump K p (flag T)) -
      diag K L (flag S) (run p (flag T))) by unfold drift; ring,abs_mul,abs_neg,abs_of_nonneg hi,
      abs_sub_comm (linkWeight L p * drift K p L S T),← sub_mul,
      abs_mul (primeWeight L p - linkWeight L p),abs_of_nonneg h1]
  have hj := mul_le_mul_of_nonneg_left he hi
  rw [mul_add] at hj
  exact (add_le_add (hj.trans (add_le_add (link_charge hl hp) (link_charge hl hp)))
    (mul_le_mul h2 h0 (abs_nonneg _) (h1.trans h2))).trans_eq (by ring)

theorem drift_own (hs : S ⊆ ids K) (p : ℕ) (L : ℝ) (T : Finset ℕ) :
    drift K p L S T = ∑ k ∈ S, mass L k * (flag T k - flag T (k*p)) := by
  rw [drift,Pair.diag,Pair.diag,← sum_sub_distrib,← sum_on_mask hs]
  exact sum_congr rfl fun k _ => by unfold run; ring

theorem clock_change (hL : 100 ≤ L) (hK : Real.log K ≤ L)
    (h1 : GoodWindow l r) (hp : p.Prime) (S : Finset ℕ) (ht : T ⊆ ids K) (u v : ℝ) :
    |linkWeight L p * clockT K L l r u v (flag S) (flag T) p -
      primeWeight L p * (overlap l r u v (scale L p) * drift K p L S T)| ≤ 8 * charge p/L := by
  rw [clockT,mul_left_comm (linkWeight L p),mul_left_comm (primeWeight L p),← mul_sub,
    abs_mul,abs_of_nonneg (overlap_nonneg _ _ _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((overlap_le h1.order _ _ _).trans h1.length)).trans
    (change_drift hL hK hp S ht)

end PrimeGaps.Mesh

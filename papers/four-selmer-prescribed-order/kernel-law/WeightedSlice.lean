import TailMajor
open Finset Filter Topology
noncomputable section
namespace FourSelmer.Flip
local notation "q" => ((2:ℝ)⁻¹)

def slice (m : ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ := w j * (law (2*m-j) j:ℝ)
def sliceError (m N : ℕ) (δ : ℝ) : ℝ := N*(4/3*q^(2*m-N)) + 2*δ + 2*tailBase N

variable {w : ℕ → ℝ} {g δ : ℝ} {m N : ℕ}
  (hn : 3 ≤ N) (hm : N ≤ 2*m)
  (hw : ∀ j, w j ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1)
  (hd : 0 ≤ δ) (hl : ∀ j, j < N → |w j - g| ≤ δ)

include hn hm hw hg hd hl in
lemma slice_point (j : ℕ) :
    |slice m w j - 2*g*mu j| ≤
      (if j < N then 4/3*q^(2*m-N) else 0) + 2*δ*mu j + tailBase N*q^j := by
  have hu := mu_nonneg j
  have hk : 0 ≤ (law (2*m-j) j:ℝ) := by exact_mod_cast law_nonneg (2*m-j) j
  obtain ⟨hw₀,hw₁⟩ := hw j
  obtain ⟨hg₀,hg₁⟩ := hg
  unfold slice
  split
  next hj =>
    have he := slice_cell (m:=m) (j:=j) (by omega)
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : 0 ≤ q) (by norm_num : q ≤ 1)
        (show 2*m-N ≤ 2*m-j by omega)) (by norm_num : (0:ℝ) ≤ 4/3)
    apply le_trans _ (le_add_of_nonneg_right (by unfold tailBase; positivity))
    rw [show w j*(law (2*m-j) j:ℝ)-2*g*mu j =
      w j*((law (2*m-j) j:ℝ)-2*mu j)+(w j-g)*(2*mu j) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hw₀,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*mu j)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hw₁).trans (he.trans hb))
      ((mul_le_mul_of_nonneg_right (hl j hj) (by positivity)).trans_eq (by ring))
  next hj =>
    have ht := tail_bound hn (le_of_not_gt hj)
    have hu' := (mu_tail j).trans ht
    have hk' := (law_tail (2*m-j) j).trans ht
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

include hn hm hw hg hd hl in
theorem slice_l1 : Summable (fun j => |slice m w j - 2*g*mu j|) ∧
    ∑' j, |slice m w j - 2*g*mu j| ≤ sliceError m N δ := by
  have ha := major_mass N (4/3*q^(2*m-N)) δ
  have he := slice_point hn hm hw hg hd hl
  have hu := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he ha.summable
  exact ⟨hu,(hu.tsum_le_tsum he ha.summable).trans_eq ha.tsum_eq⟩
#print axioms slice_l1
end FourSelmer.Flip

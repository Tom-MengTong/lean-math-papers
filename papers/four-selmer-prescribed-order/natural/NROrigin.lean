import NRBoth

/-! Smith I, Theorem 1.5, is used at one path only. Its numerator
has a strict cutoff and its denominator is 2H, not the sample size. -/
open Finset Filter Real Topology FourSelmer.Sieve FourSelmer.Walk FourSelmer.Flip
noncomputable section
open scoped Classical
namespace FourSelmer.Change

def firstCount (g : ℤ → Path) (H : ℕ) : ℝ :=
  ((points false (H-1)).filter (fun d => ∀ j, g d j=0)).card / (2*(H:ℝ))

def Qualitative (g : ℤ → Path) :=
  Tendsto (firstCount g) atTop (𝓝 (mu 0))

lemma first_interval {H : ℕ} {d : ℤ} :
    d ∈ points false (H-1) ↔ d ≠ 0 ∧ d.natAbs < H := by
  rw [points_mem]
  have := Int.natAbs_pos (a:=d)
  simp
  omega

lemma all_zero (g : ℤ → Path) (H : ℕ) :
    Walk.count (points false H) g {nullPath} =
     (((points false H).filter (fun d => ∀ j, g d j=0)).card:ℝ) := by
  have e (d : ℤ) : g d ∈ ({nullPath} : Set Path) ↔ ∀ j, g d j=0 :=
    funext_iff
  simp_rw [Walk.count,e]
  rw [Finset.sum_boole]

lemma first_shift (g : ℤ → Path) {N : ℕ} (p : 0 < N) :
    sample (points false) g N {nullPath} = firstCount g (N+1) * (1+1/(N:ℝ)) := by
  have a : 0 < (N:ℝ) := by exact_mod_cast p
  rw [sample,all_zero,card_eq,show pairs false N=signedBox N from rfl,
    signed_card,firstCount,Nat.add_sub_cancel]
  push_cast
  field_simp

theorem cutoff {g : ℤ → Path} (h : Qualitative g) :
    OriginTest (sample (points false) g) := by
  have w := (tendsto_const_nhds (x:=(1:ℝ))).add
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  have z := (Tendsto.comp h (tendsto_add_atTop_nat 1)).mul w
  rw [add_zero,mul_one] at z
  exact z.congr' ((eventually_gt_atTop 0).mono (fun _ p => (first_shift g p).symm))

#print axioms first_interval
#print axioms cutoff
end FourSelmer.Change

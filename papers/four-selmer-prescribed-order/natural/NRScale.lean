import NRLog
open Filter Real Topology FourSelmer.Natural
noncomputable section
namespace FourSelmer.Change

def cut (H : ℕ) := H.sqrt.sqrt

lemma tends : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.2 fun n => (eventually_ge_atTop (n*n)).mono fun _ v => Nat.le_sqrt.mpr v

lemma enough {H : ℕ} (h : 2 ≤ H.sqrt) : H ≤ H.sqrt^4 := by
  have a : H.sqrt.succ ≤ H.sqrt^2 := by nlinarith
  refine (Nat.lt_succ_sqrt H).le.trans ?_
  exact (Nat.mul_le_mul a a).trans_eq (by ring)

lemma upper_root (H : ℕ) : √(√(H:ℝ)) ≤ cut H+1 := by
  have p : √(H:ℝ) ≤ H.sqrt+1 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sq]
    exact_mod_cast (Nat.lt_succ_sqrt H).le
  refine sqrt_le_iff.mpr ⟨by positivity,p.trans ?_⟩
  rw [sq,cut]
  exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt H.sqrt)

lemma root_div {H b : ℕ} (p : 0 < b) (bnd : b ≤ H.sqrt) :
    H.sqrt ≤ H/b :=
  (Nat.le_div_iff_mul_le p).2 ((Nat.mul_le_mul_left _ bnd).trans (Nat.sqrt_le H))

lemma small_div {u H : ℕ} (p : 0 < u) (v : u ≤ cut H) : H.sqrt ≤ H/u^2 :=
  root_div (by positivity) (by rw [sq];exact Nat.le_sqrt.mp v)

variable {c : ℝ}

structure Ready (c : ℝ) (H : ℕ) : Prop where
  hp : 0 < H
  root : √(H:ℝ) ≤ H*speed (c/2) H
  cp : 0 < cut H
  last : 1/(cut H:ℝ) ≤ 2*speed (c/2) H
  lift : ∀ Y : ℕ, H.sqrt ≤ Y → speed c Y ≤ speed (c/2) H

lemma ready (hc : 0 < c) : ∀ᶠ H : ℕ in atTop, Ready c H := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨n,u⟩ := eventually_atTop.1 (t.eventually deep)
  filter_upwards [eventually_gt_atTop 0,t.eventually (budget (half_pos hc)),
    tends.eventually (eventually_ge_atTop (max 2 n))] with H hp d b
  have cp : 0 < cut H := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hp)
  have r : 0 < (cut H:ℝ) := by exact_mod_cast cp
  refine ⟨hp,d.root,cp,?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left d.fourth (by norm_num : (0:ℝ)≤2))
    rw [←mul_div_assoc,div_le_div_iff₀ r (by positivity)]
    have e : 1 ≤ (cut H:ℝ) := by exact_mod_cast cp
    linarith [upper_root H]
  intro Y y
  have k : max 2 n ≤ H.sqrt := b
  exact speed_compare hc (u Y (by omega)) d.toDeep (by
    exact_mod_cast (enough (by omega : 2 ≤ H.sqrt)).trans (Nat.pow_le_pow_left y 4))

#print axioms ready
end FourSelmer.Change

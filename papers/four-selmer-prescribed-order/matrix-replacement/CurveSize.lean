import DiagramReplace

/-! The elementary row hypotheses in the rational-curve calculation
hold uniformly at the same growing height and varying affine offset. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {h j z p s d n : ℕ} {F X : ℝ} {B P Q : Finset ℕ} {l k : ℤ} {m : List ℕ}

lemma smaller (r : Range X F h j) (hs : (s:ℝ) ≤ cap h 160)
    (hp : X ≤ F*p) : s < p := by
  have hf := r.hf
  have hx := r.hx
  have hu : (2:ℝ)*F*s ≤ X := calc
    _ ≤ cap h 1 * cap h 160 :=
      mul_le_mul (le_trans (by linarith) r.tiny) hs (by positivity) (cap_pos _ _).le
    _ ≤ √X := by
      rw [cap_mul]
      exact (cap_mono h (by norm_num : (1:ℝ)+160 ≤ 321)).trans r.high
    _ ≤ X := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  by_contra! hh
  have hh' : (p:ℝ) ≤ s := by exact_mod_cast hh
  have hb := hp.trans (mul_le_mul_of_nonneg_left hh' (by linarith : 0 ≤ F))
  linarith

lemma twist_bounds (hq : Pool8 h Q)
    (hm : m ∈ tuples n Q) (hn : n = 2*h) :
    twist m ≠ 0 ∧ (twist m:ℝ) ≤ cap h 160 := by
  have ht := (mem_tuples _ _ _).mp hm
  have hh : m.toFinset ⊆ Q := fun q he => ht.2.1 q (List.mem_toFinset.mp he)
  have hc : m.toFinset.card ≤ 2*h := by
    rw [List.toFinset_card_of_nodup (pairwise_distinct hq.basic hm),ht.1,hn]
  exact ⟨(prod_pos fun q he => (hq.basic q (hh he)).1.pos).ne',hq.size hh hc⟩

lemma not_factor (hb : ∀ b ∈ B, b.Prime ∧ Odd b) (u : Supported B l k F X)
    (hp : p.Prime) (hf : 1 ≤ F) (hx : F*(8 * ∏ b ∈ B, b : ℕ) < X)
    (hl : X ≤ F*p) (hu : 0 < l*(p:ℤ)+k) :
    ¬p ∣ l.natAbs ∧ ¬p ∣ affineValue l k p := by
  have h : ¬p ∣ l.natAbs*k.natAbs := by
    intro hd
    have he := Nat.le_of_dvd (modulus_conditions hb).1 (u.supp p hp hd)
    exact not_le_of_gt hx (hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he)
      (zero_le_one.trans hf)))
  refine ⟨fun e => h (dvd_mul_of_dvd_left e _),fun e => h (dvd_mul_of_dvd_right ?_ _)⟩
  have ha : ((affineValue l k p:ℕ):ℤ) = l*p+k := Int.toNat_of_nonneg hu.le
  have he : (p:ℤ) ∣ (affineValue l k p:ℤ) := by exact_mod_cast e
  rw [ha] at he
  have hk : (p:ℤ) ∣ k := (dvd_add_right (dvd_mul_left (p:ℤ) l)).mp he
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr hk

structure RowSize (l k : ℤ) (p d : ℕ) : Prop where
  prime : p.Prime
  p2 : p ≠ 2
  nonzero : d ≠ 0
  small : d < p
  smallN : d < affineValue l k p
  free : Squarefree (affineValue l k p)
  odd : ¬ 2 ∣ affineValue l k p
  lp : ¬ p ∣ l.natAbs
  np : ¬ p ∣ affineValue l k p
  pos : 0 < l*(p:ℤ)+k
  k0 : k ≠ 0

theorem row_size (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    (r : Range X F h j) (s : Scope P Q l k h)
    (u : Supported B l k F X) (hx : F*(8 * ∏ b ∈ B, b : ℕ) < X)
    (hp : p ∈ P) (hl : X ≤ F*p) (hu : X ≤ F*affineValue l k p)
    (hm : m ∈ tuples n Q) (hn : n = 2*h) : RowSize l k p (twist m) := by
  obtain ⟨hd,hs⟩ := twist_bounds s.pool hm hn
  obtain ⟨he,hv⟩ := not_factor hb u (s.prime p hp) r.hf hx hl (s.positive p hp)
  exact ⟨s.prime _ hp,fun e => by have := s.odd _ hp; rw [e] at this; norm_num at this,
    hd,smaller r hs hl,smaller r hs hu,s.free _ hp,
      (show ¬2 ∣ affineValue l k p from by
        have hh := Nat.odd_iff.mp (s.oddN _ hp)
        exact fun h => by rw [Nat.mod_eq_zero_of_dvd h] at hh; contradiction),
    he,hv,s.positive _ hp,u.hk⟩

#print axioms row_size
end
end FourSelmer.Pick

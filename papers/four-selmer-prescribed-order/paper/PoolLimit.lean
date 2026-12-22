import Window

/-! The exact leading term for the full allowed union, using only
fixed-modulus prime number theorems. -/

open Finset Real Filter Topology
namespace FourSelmer
noncomputable section

variable {M : ℕ} [NeZero M] {A : Finset (ZMod M)}

def classCount (A : Finset (ZMod M)) (x : ℝ) :=
  (upto x).filter fun p : ℕ => (p : ZMod M) ∈ A

private theorem fixed_exact (A : Finset (ZMod M)) {x : ℝ} (hx : 0 ≤ x) :
    ((classCount A x).card:ℝ) = ∑ a ∈ A, ((fixedPrimes a x).card:ℝ) := by
  have hm : ∀ p ∈ classCount A x, (p : ZMod M) ∈ A :=
    fun _ hp => (mem_filter.mp hp).2
  have he (a : ZMod M) (ha : a ∈ A) :
      (classCount A x).filter (fun p : ℕ => (p:ZMod M) = a) = fixedPrimes a x := by
    ext p
    rw [mem_filter,classCount,mem_filter,mem_upto,fixedPrimes,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hp,hx'⟩,_⟩,he⟩
      refine ⟨⟨hp.pos,Nat.le_floor hx'⟩,hp,(ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
      rw [he,ZMod.natCast_zmod_val]
    · rintro ⟨⟨_,h⟩,hp,he⟩
      have hh := ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans
        (ZMod.natCast_zmod_val a)
      exact ⟨⟨⟨hp,(Nat.cast_le.mpr h).trans (Nat.floor_le hx)⟩,hh.symm ▸ ha⟩,hh⟩
  have H := sum_fiberwise_of_maps_to (g:=fun p : ℕ => (p:ZMod M)) hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at H
  exact H.symm.trans (sum_congr rfl fun a ha => by rw [he a ha])

theorem class_limit (hu : ∀ a ∈ A, IsUnit a) :
    Tendsto (fun x : ℝ => (classCount A x).card * log x / x)
      atTop (𝓝 ((A.card:ℝ) * (M.totient:ℝ)⁻¹)) := by
  have ha (a : ZMod M) (h : a ∈ A) :
      Tendsto (fun x : ℝ => ((fixedPrimes a x).card:ℝ) * log x / x)
        atTop (𝓝 (M.totient:ℝ)⁻¹) := by
    have hc := (ZMod.isUnit_iff_coprime a.val M).mp (by simpa using hu a h)
    exact Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc
  have H := tendsto_finsetSum A ha
  rw [sum_const,nsmul_eq_mul] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [fixed_exact A hx,sum_mul,Finset.sum_div]

theorem half_interval_limit (hu : ∀ a ∈ A, IsUnit a) :
    Tendsto (fun x : ℝ => (primePool A x (x/2)).card * log x / x)
      atTop (𝓝 ((A.card:ℝ)*(M.totient:ℝ)⁻¹ / 2)) := by
  have h := class_limit hu
  have ht : Tendsto (fun x : ℝ => x/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hr : Tendsto (fun x : ℝ => 1/2+(log 2/2)*(log (x/2))⁻¹) atTop (𝓝 (1/2:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).add
      (((tendsto_log_atTop.comp ht).inv_tendsto_atTop).const_mul (log 2/2))
  have hs := h.sub ((h.comp ht).mul hr)
  rw [show (A.card:ℝ)*(M.totient:ℝ)⁻¹ -
    (A.card:ℝ)*(M.totient:ℝ)⁻¹*(1/2) = (A.card:ℝ)*(M.totient:ℝ)⁻¹/2 by ring] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop (2:ℝ)] with x hx
  have hp : 0 < x := by linarith
  have hl : 0 < log (x/2) := log_pos (by linarith)
  have hu' : classCount A (x/2) ⊆ classCount A x := by
    intro p he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    obtain ⟨hp',hy⟩ := (mem_upto _ _).mp he
    exact mem_filter.mpr ⟨(mem_upto _ _).mpr ⟨hp',by linarith⟩,ha⟩
  have hd : primePool A x (x/2) = classCount A x \ classCount A (x/2) := by
    ext p
    simp only [primePool,classCount,mem_filter,Finset.mem_sdiff]
    tauto
  simp only [Function.comp_apply,hd,card_sdiff_of_subset hu',Nat.cast_sub (card_le_card hu')]
  have he : log x = log (x/2) + log 2 := by rw [log_div hp.ne' (by norm_num)]; ring
  rw [he]
  field_simp

theorem pool_limit (ha : Allowed A) :
    Tendsto (fun h : ℕ => (window A h).card * log (cutoff h) / cutoff h)
      atTop (𝓝 ((A.card:ℝ)*(M.totient:ℝ)⁻¹ / 2)) := by
  have ht : Tendsto cutoff atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro n
    unfold cutoff
    linarith [add_one_le_exp (80*(n:ℝ)),Nat.cast_nonneg (α:=ℝ) n]
  exact (half_interval_limit ha.units).comp ht

#print axioms pool_limit
end
end FourSelmer

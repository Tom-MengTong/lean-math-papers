import DivisorBox
import DivisorMean
/-! Count the actually used labels. In the one-source W branch the
small divisor varies up to a power of X. The congruence of modulus
U/gcd(U,z) saves the reciprocal weight needed for this coordinate. -/
open Finset Real
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {Γ Θ : Type} [Fintype Γ] {Z J : ℕ} {L : Finset Θ}

lemma harmonic_bound (J : ℕ) :
    ∑ u ∈ Ioc 0 (2^J : ℕ), (u:ℝ)⁻¹ ≤ 1+J := by
  let T := Ioc 0 (2^J : ℕ)
  rw [← sum_filter_add_sum_filter_not T (fun i => i = 1)]
  have h₁ : T.filter (fun d => d = 1) ⊆ {1} :=
    fun d h => mem_singleton.mpr (mem_filter.mp h).2
  refine add_le_add ((sum_le_sum_of_subset_of_nonneg h₁ (fun i _ _ => by positivity)).trans
    (by simp)) (reciprocal_cost _ ?_)
  intro i hi
  obtain ⟨hh,hne⟩ := mem_filter.mp hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hh
  exact ⟨by omega,hb⟩

theorem along_key {A : Type} (S : Finset A) (key : Γ → A)
    (inside : ∀ i, key i ∈ S) (hk : Function.Injective key)
    (f : Γ → ℝ) (b : A → ℝ) (hb : ∀ x, 0 ≤ b x) (hf : ∀ i, f i ≤ b (key i)) :
    (∑ i, f i) ≤ ∑ x ∈ S, b x := by
  have hs : univ.image key ⊆ S := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact inside i
  refine (sum_le_sum (fun i _ => hf i)).trans ?_
  rw [← sum_image hk.injOn]
  exact sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => hb _)

theorem w_area (lab : Γ → Θ) (z u : Γ → ℕ) (s : Γ → Bool)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 Z)
    (hu : ∀ i, u i ∈ Ioc 0 (2^J))
    (hk : Function.Injective fun i => (lab i,z i,u i,s i))
    (f : Γ → ℝ) {V : ℝ} (hV : 0 ≤ V)
    (hf : ∀ i, f i ≤ V / clean (u i) (z i)) :
    (∑ i, f i) ≤ (L.card:ℝ) * Z^2 * (1+J) * 2 * V := by
  let S := L ×ˢ Ioc 0 Z ×ˢ Ioc 0 (2^J:ℕ) ×ˢ (univ : Finset Bool)
  let b (x : Θ × ℕ × ℕ × Bool) := V * Z * (x.2.2.1 : ℝ)⁻¹
  have hb (x) : 0 ≤ b x := by unfold b; positivity
  have hw (i : Γ) : f i ≤ b (lab i,z i,u i,s i) := by
    have au := (mem_Ioc.mp (hu i)).1
    have az := mem_Ioc.mp (hz i)
    have h₁ : 0 < (clean (u i) (z i) : ℝ) := Nat.cast_pos.mpr (clean_pos au _)
    have h₂ : (u i:ℝ) ≤ clean (u i) (z i) * (Z:ℝ) :=
      by exact_mod_cast (clean_loss az.1 _).trans (Nat.mul_le_mul_left _ az.2)
    refine (hf i).trans ?_
    dsimp only [b]
    rw [←div_eq_mul_inv,div_le_div_iff₀ h₁ (Nat.cast_pos.mpr au),mul_assoc,
        mul_comm (Z:ℝ)]
    exact mul_le_mul_of_nonneg_left h₂ hV
  refine (along_key S _ (fun i => by simp only [S,mem_product]; exact
    ⟨hs i,hz i,hu i,mem_univ _⟩) hk f b hb hw).trans ?_
  simp only [S,b,sum_product,sum_const,card_univ,Fintype.card_bool,Nat.card_Ioc,
    tsub_zero,nsmul_eq_mul,←mul_sum]
  push_cast
  have hh := harmonic_bound J
  calc
    _ ≤ V * Z * (L.card * (Z * (2 * (1 + (J:ℝ))))) := by gcongr
    _ = _ := by ring

lemma y_card (lab : Γ → Θ) (z d : Γ → ℕ)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 Z) (hd : ∀ i, d i ∈ Ioc 0 Z)
    (hk : Function.Injective fun i => (lab i,z i,d i)) :
    Fintype.card Γ ≤ L.card * Z^2 := by
  let S := L ×ˢ Ioc 0 Z ×ˢ Ioc 0 Z
  have he : (univ : Finset Γ).card ≤ S.card :=
    card_le_card_of_injOn _ (fun i _ => mem_product.mpr
      ⟨hs i,mem_product.mpr ⟨hz i,hd i⟩⟩) hk.injOn
  simpa [S,pow_two] using he

lemma xy_card (lab : Γ → Θ) (z z' d : Γ → ℕ)
    (hs : ∀ i, lab i ∈ L) (hz : ∀ i, z i ∈ Ioc 0 Z)
    (hz' : ∀ i, z' i ∈ Ioc 0 Z) (hd : ∀ i, d i ∈ Ioc 0 Z)
    (hk : Function.Injective fun i => (lab i,z i,z' i,d i)) :
    Fintype.card Γ ≤ L.card * Z^3 := by
  let S := L ×ˢ Ioc 0 Z ×ˢ Ioc 0 Z ×ˢ Ioc 0 Z
  have he : (univ : Finset Γ).card ≤ S.card :=
    card_le_card_of_injOn _ (fun i _ => mem_product.mpr
      ⟨hs i,mem_product.mpr ⟨hz i,mem_product.mpr ⟨hz' i,hd i⟩⟩⟩) hk.injOn
  simpa [S,pow_succ,Nat.mul_assoc] using he

#print axioms w_area
#print axioms xy_card
end
end FourSelmer.NormGrid

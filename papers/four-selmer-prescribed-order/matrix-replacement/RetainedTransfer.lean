import PivotMasks

/-! The genuine retained set is detectable from the public data.
In particular the rank test on a second row need not be assumed. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {h t U V p p' q : ℕ} {m : List ℕ}

lemma spans_of_size (hf : Squarefree U) (ht : U.primeFactors.card = t)
    (hn : U.primeFactors.Nonempty) (hc : ∀ q ∈ m, U.Coprime q)
    (he : (piv t U m).card = t-1) : Spans U m := by
  obtain ⟨s,hs⟩ := hn
  let H := piv t U m
  let v := indexedColumn U m
  let P := U.primeFactors
  have h := piv_actual hf ht m
  have eq : expansions v H = Submodule.span F₂ (selected U m) := by
    rw [h.span,indexed_image]
  have hle : expansions v H ≤ plane P := by
    rw [eq]
    exact Submodule.span_le.mpr (selected_in_plane hf hc)
  have hm (T : Finset ℕ) (e : T ∈ H.powerset) : ∑ i ∈ T, v i ∈ plane P :=
    hle ⟨T,mem_powerset.mp e,rfl⟩
  let f (T : Finset ℕ) := projectBits P s (∑ i ∈ T, v i)
  have hall : H.powerset.image f = (P.erase s).powerset := by
    apply eq_of_subset_of_card_le
    · intro T hT
      obtain ⟨S,_,rfl⟩ := mem_image.mp hT
      exact mem_powerset.mpr (filter_subset _ _)
    · have hin : Set.InjOn f (H.powerset : Set (Finset ℕ)) := fun A ha B hb e =>
        h.sum_unique (mem_powerset.mp ha) (mem_powerset.mp hb) (project_inj hs (hm _ ha) (hm _ hb) e)
      rw [card_image_of_injOn hin,card_powerset,card_powerset,card_erase_of_mem hs,he,ht]
  unfold Spans
  rw [←eq]
  apply le_antisymm hle
  intro x hx
  have hh : projectBits P s x ∈ H.powerset.image f := by
    rw [hall]; exact mem_powerset.mpr (filter_subset _ _)
  obtain ⟨T,hT,hfT⟩ := mem_image.mp hh
  exact ⟨T,mem_powerset.mp hT,project_inj hs (hm _ hT) hx hfT⟩

lemma cop_mod (he : p%q = p'%q) (hp : q.Coprime p) : q.Coprime p' := by
  unfold Nat.Coprime at hp ⊢
  rw [Nat.gcd_rec q p,he,← Nat.gcd_rec q p'] at hp
  exact hp

lemma on_tuple (h : Retained p U t m) (hq : q ∈ m) :
    p.Coprime q ∧ U.Coprime q := by
  have hd : q ∣ modulus m.toFinset := dvd_prod_of_mem (fun i => i) (List.mem_toFinset.mpr hq)
  exact Nat.coprime_mul_iff_left.mp (Nat.Coprime.of_dvd_right hd h.1.symm)

lemma EqualData.retained (e : EqualData t p p' U V m)
    (hf : Squarefree U) (hf' : Squarefree V) (ht : U.primeFactors.card = t)
    (ht' : V.primeFactors.card = t) (ht0 : 0 < t)
    (good : Retained p U h m) : Retained p' V h m := by
  have he (q : ℕ) (hq : q ∈ m) : q.Coprime (p'*V) := by
    obtain ⟨a,b⟩ := on_tuple good hq
    exact Nat.coprime_mul_iff_right.mpr
      ⟨cop_mod (e.pmod q hq) a.symm,cop_mod (e.umod q hq) b.symm⟩
  have h1 : U.primeFactors.Nonempty := card_pos.mp (by omega)
  have h2 : V.primeFactors.Nonempty := card_pos.mp (by omega)
  refine ⟨Nat.coprime_prod_left_iff.mpr fun q hq => he q (List.mem_toFinset.mp hq),
    spans_of_size hf' ht' h2 (fun q hq =>
      (Nat.coprime_mul_iff_right.mp (he q hq)).2.symm) ?_,?_⟩
  · rw [←e.pivots]; exact piv_size hf ht h1 good.2.1
  · rw [ht',←ht]; exact good.2.2

#print axioms spans_of_size
#print axioms EqualData.retained
end
end FourSelmer.Pick

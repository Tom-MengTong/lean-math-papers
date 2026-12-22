import NYLabels
/-! The height cutoff and the local tuple give the entire sampling
fibre, without multiplicity or further congruence conditions. -/
open FourSelmer.Sieve FourSelmer.Walk Finset
open scoped Classical
noncomputable section
namespace FourSelmer.Character
variable {B Y : ℕ} {i : Index}

theorem decode_char (L : Level B) (χ : X ℚ) :
    label B χ ∈ cells B ∧ height B χ ∈ cluster B (label B χ) (height B χ) ∧
    line (label B χ) (height B χ) = χ := by
  obtain ⟨s,rfl⟩ := equiv.surjective χ
  have h : encode s.val ∈ sfBox s.val.natAbs :=
    sf_mem.mpr ⟨⟨Int.natAbs_pos.mpr s.property.ne_zero, le_rfl⟩, Int.squarefree_natAbs.mpr s.property⟩
  obtain ⟨a,t,g⟩ := from_free L h
  rw [label,Equiv.symm_apply_apply,height_rep]
  refine ⟨a,t,?_⟩
  change indexed (value (row (code B (encode s.val))
    ((encode s.val).2 / Sieve.a (code B (encode s.val))))) = _
  rw [g,decode,indexed_eq s.property]

lemma cluster_le {u v n : ℕ} (t : n ∈ cluster B i u) (h : n ≤ v) :
    n ∈ cluster B i v :=
  cluster_mem.mpr ⟨⟨(cluster_mem.mp t).1.1,h⟩,(cluster_mem.mp t).2⟩

lemma height_bound (L : Level B) (χ : X ℚ) :
    (equiv.symm χ).val.natAbs ≤ B * height B χ := by
  obtain ⟨s,rfl⟩ := equiv.surjective χ
  rw [Equiv.symm_apply_apply,height_rep]
  have g := Nat.gcd_dvd_left s.val.natAbs B
  exact (Nat.mul_div_cancel' g).symm.le.trans
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd L.pos (Nat.gcd_dvd_right _ _)))

def fibre (B : ℕ) (l : Tuple B) (Y : ℕ) :=
  ((points true (B*Y)).image indexed).filter (fun χ => tuple B χ = l ∧ height B χ ≤ Y)

theorem mem_fibre (L : Level B) {l : Tuple B} {χ : X ℚ} :
    χ ∈ fibre B l Y ↔ tuple B χ = l ∧ height B χ ≤ Y := by
  rw [fibre,mem_filter]
  refine and_iff_right_of_imp fun h => mem_image.mpr ?_
  refine ⟨(equiv.symm χ).val, points_mem.mpr ⟨⟨(equiv.symm χ).property.ne_zero,
    (height_bound L χ).trans (Nat.mul_le_mul_left _ h.2)⟩,fun _ => (equiv.symm χ).property⟩,?_⟩
  rw [indexed_eq (equiv.symm χ).property]
  exact equiv.apply_symm_apply χ

theorem exact_fibre (L : Level B) {ψ : X ℚ} (t : label B ψ=i) (Y : ℕ) :
    fibre B (tuple B ψ) Y = (cluster B i Y).image (line i) := by
  have p := t ▸ (decode_char L ψ).1
  ext χ
  rw [mem_fibre L,tuple_eq L,t,mem_image]
  constructor
  · rintro ⟨g,v⟩
    obtain ⟨_,m,n⟩ := decode_char L χ
    rw [g] at m n
    exact ⟨_,cluster_le m v,n⟩
  · rintro ⟨n,h,rfl⟩
    obtain ⟨u,j⟩ := line_eq L p h
    exact ⟨u,j.le.trans (cluster_mem.mp h).1.2⟩

lemma line_inj (L : Level B) (h : i ∈ cells B) (Y : ℕ) :
    Set.InjOn (line i) (cluster B i Y) := by
  intro n v m t e
  exact (line_eq L h v).2.symm.trans ((congrArg (height B) e).trans (line_eq L h t).2)

theorem l1_fibre (L : Level B) {ψ : X ℚ} (t : label B ψ=i)
    (Y : ℕ) (f : X ℚ → Path) (b : ℕ) :
    l1 (fibre B (tuple B ψ) Y) f b = l1 (cluster B i Y) (f ∘ line i) b := by
  have p : i ∈ cells B := t ▸ (decode_char L ψ).1
  have j := line_inj L p Y
  rw [exact_fibre L t]
  apply tsum_congr
  intro w
  simp only [empirical,card_image_of_injOn j,sum_image j,Function.comp_apply]

#print axioms decode_char
#print axioms mem_fibre
#print axioms exact_fibre
#print axioms l1_fibre
end FourSelmer.Character

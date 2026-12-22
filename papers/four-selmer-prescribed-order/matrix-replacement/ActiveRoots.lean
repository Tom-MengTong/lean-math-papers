import EndpointSigns

/-! A projected p occurs for at least one completion. Its source
conditions are independent of which completion is used as witness. -/
open Finset Real FourSelmer.Replace FourSelmer.Short FourSelmer.Chart
namespace FourSelmer.NormGrid.Ends
noncomputable section
open scoped Classical
variable {h n : ℕ} {Q P S : Finset ℕ} {r : List ℕ} {l k : ℤ} {Θ : Type}
  (e : Ends r) (a : ReadingTable) (d : Scope P Q l k h) (hr : r ∈ tuples n Q)
  (y : Part (n+1) h) (j : Fin (n+1)) (lab : ℕ → Θ)

structure Qualified (e : Ends r) (t : ℕ) (l k : ℤ) (p : ℕ) : Prop where
  card : (affineValue l k p).primeFactors.card = t
  avoid : Nat.Coprime (modulus e.I) (affineValue l k p)
  W : ∀ q ∈ e.I, jacobiSym (p:ℤ) q = 1
  Y : ∀ q ∈ e.J, jacobiSym (affineValue l k p:ℤ) q = 1
  zero : ∑ q ∈ e.J, bitsAt t (affineValue l k p) q = 0

lemma listed (sub : S ⊆ P)
    (qual : ∀ p ∈ S, e.Qualified (y.1.val+1) l k p)
    (label_count : ((S.image lab).card:ℝ) ≤ cap h 171) :
    Nonempty (Listed (e.row a d hr y j S lab)) := by
  refine ⟨⟨label_count,fun p hp => sorted (d.free p (sub hp)) (qual p hp).card,?_⟩⟩
  exact fun p hp => bits_eq (d.free p (sub hp)) (qual p hp).card

lemma haveW (hn : n+1 = 2*h) (sub : S ⊆ P)
    (qual : ∀ p ∈ S, e.Qualified (y.1.val+1) l k p) (hne : e.I.Nonempty) :
    ∃ L : LeftFormula (e.gate a d j) S h,
        L.toBranch.realizes (e.row a d hr y j S lab).W := by
  have hc (p : ℕ) (hp : p ∈ S) : Eligible e.I (id p) := d.left (sub hp) (qual p hp).W
  have hg : ∀ q ∈ Q, (e.gate a d j).allow q → putAt j (r,q) ∈ tuples (n+1) Q :=
    fun _ _ h => h
  have hs : e.I.card ≤ 2*h := by
    have hl := ((mem_tuples _ _ _).mp hr).1
    exact (card_le_card e.subI).trans ((List.toFinset_card_of_nodup
      (pairwise_distinct d.pool.basic hr)).le.trans (by omega))
  refine ⟨⟨onDeleted a.root d.pool hn hr e.subI hne hg hc,
    fun p hp => d.large p (sub hp) _ (deleted_support hr e.subI) hs,
    fun p hp => (qual p hp).avoid⟩,?_⟩
  exact onDeleted_realizes a.root d.pool hn hr e.subI hne hg hc

lemma haveY (hn : n+1 = 2*h) (sub : S ⊆ P)
    (qual : ∀ p ∈ S, e.Qualified (y.1.val+1) l k p) (hne : e.J.Nonempty) :
    ∃ R : Branch (e.gate a d j) S (affineValue l k) h,
        R.realizes (e.row a d hr y j S lab).Y := by
  have hc (p : ℕ) (hp : p ∈ S) : Eligible e.J (affineValue l k p) :=
    d.right (sub hp) (qual p hp).card (qual p hp).Y (qual p hp).zero
  have hg : ∀ q ∈ Q, (e.gate a d j).allow q → putAt j (r,q) ∈ tuples (n+1) Q :=
    fun _ _ h => h
  refine ⟨onDeleted a.root d.pool hn hr e.subJ hne hg hc,?_⟩
  intro p hp q hq hs
  rw [e.at_new a d hr y j S lab hq hs.1]
  exact onDeleted_realizes a.root d.pool hn hr e.subJ hne hg hc p hp q hq hs

lemma computed {both : Prop} (hn : n+1 = 2*h) (sub : S ⊆ P)
    (qual : ∀ p ∈ S, e.Qualified (y.1.val+1) l k p)
    (hne : e.I.Nonempty ∨ e.J.Nonempty)
    (hb : e.I.Nonempty → e.J.Nonempty → both) :
    Computed both (e.row a d hr y j S lab) := by
  rcases e.I.eq_empty_or_nonempty with hI|hI
  · have hJ := hne.resolve_left (by simp [hI])
    obtain ⟨w,hw⟩ := e.haveY a d hr y j lab hn sub qual hJ
    refine Or.inr (Or.inl ⟨w,?_⟩)
    intro p hp q hq hs
    change (e.row a d hr y j S lab).W p q * (e.row a d hr y j S lab).Y p q = _
    have ht : (e.row a d hr y j S lab).W p q = 1 := by simp only [row,hI,reading_empty]
    rw [ht,one_mul]
    exact hw p hp q hq hs
  obtain ⟨w,hw⟩ := e.haveW a d hr y j lab hn sub qual hI
  rcases e.J.eq_empty_or_nonempty with hJ|hJ
  · refine Or.inl ⟨w,?_⟩
    intro p hp q hq hs
    change (e.row a d hr y j S lab).W p q * (e.row a d hr y j S lab).Y p q = _
    rw [e.at_new a d hr y j S lab hq hs.1,hJ,reading_empty,mul_one]
    exact hw p hp q hq hs
  obtain ⟨w',hw'⟩ := e.haveY a d hr y j lab hn sub qual hJ
  exact Or.inr (Or.inr ⟨hb hI hJ,w,w',hw,hw'⟩)

#print axioms listed
#print axioms computed
end
end FourSelmer.NormGrid.Ends

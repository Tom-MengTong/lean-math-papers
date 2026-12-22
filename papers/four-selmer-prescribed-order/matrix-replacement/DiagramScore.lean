import GreedyEntries

/-! The dimension shift in the CRT score is forced by the two actual
lists of basis indices, including the one redundant parity condition. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {n N Z p q t U h : ℕ} {m : List ℕ} {l k : ℤ} {P Q : Finset ℕ}
  {D : Data (n+1)} {a : ReadingTable} {c : CrossTable} {d : Frame N}

lemma all_primes (m : List ℕ) : (range m.length).image (entry m) = m.toFinset := by
  apply Subset.antisymm (supported_on (Subset.refl _))
  intro q hq
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
  exact mem_image.mpr ⟨i,mem_range.mpr hi,by rw [entry,dite_eq_left hi,he]⟩

lemma single_count (hp : q.Prime) (hu : (U:ℤ) = l*p+k) :
    Signs.countAt l k p q = (if jacobiSym (p:ℤ) q = 1 then 1 else 0) +
      (if jacobiSym (U:ℤ) q = 1 then 1 else 0) := by
  let _ : Fact q.Prime := ⟨hp⟩
  rw [Signs.countAt,dite_eq_left hp,hu]
  simp only [Signs.ones,Signs.read,Signs.bit,←jacobiSym.legendreSym.to_jacobiSym q,
    legendreSym,Int.cast_natCast,Int.cast_add,Int.cast_mul]
  simp [Bool.toNat]

theorem total_count (hq : Pool Z Q) (hm : m ∈ tuples N Q)
    (hu : (U:ℤ) = l*p+k) :
    Signs.scoreAt l k (twist m) p =
      (positivePositions p m).card + (positivePositions U m).card := by
  have hd := pairwise_distinct hq hm
  have he (i : ℕ) (hi : i ∈ range m.length) :=
    single_count (hq _ (((mem_tuples _ _ _).mp hm).2.1 _ (entry_in (mem_range.mp hi)))).1 hu
  rw [Signs.scoreAt,primeFactors_twist hq hm,←all_primes m,sum_image (inj_entry hd (Subset.refl _)),
    sum_congr rfl he,sum_add_distrib,sum_boole,sum_boole]
  simp [positivePositions]

lemma Aligned.sizes (ad : Aligned t p U m d) (hl : m.length = N) :
    d.a = (positivePositions p m).card ∧ d.b = (free t U m).card := by
  have sz {a : ℕ} {J : Finset ℕ} (e : Fin a ↪o Fin N)
      (he : ∀ i, i ∈ Set.range e ↔ atIndex N (piv t U m) i ∈ J)
      (hs : J ⊆ range m.length) : a = J.card :=
    (embed_size e (slots N (piv t U m) J) fun i => (he i).trans (slots_mem i).symm).trans
      (slots_size (hl ▸ hs))
  exact ⟨sz d.left ad.left (filter_subset _ _),
    sz d.right ad.right (sdiff_subset.trans (filter_subset _ _))⟩

theorem dim_score (hq : Pool Z Q) (hm : m ∈ tuples N Q) (hu : (U:ℤ) = l*p+k)
    (hf : Squarefree U) (ht : U.primeFactors.card = t) (hp : 0 < t)
    (hg : Retained p U h m) (ad : Aligned t p U m d) :
    d.dim = Signs.shifted t (Signs.scoreAt l k (twist m) (0+p)) := by
  obtain ⟨hw,hy⟩ := ad.sizes ((mem_tuples _ _ _).mp hm).1
  have he := piv_size hf ht (card_pos.mp (by omega)) hg.2.1
  have hh := (piv_ok t U m).sub
  have hle := card_le_card hh
  rw [zero_add,total_count hq hm hu,Frame.dim,hw,hy,free,card_sdiff_of_subset hh,
    Signs.shifted]
  omega

theorem Diagram.matches (s : Scope P Q l k h) (pos : ∀ p ∈ P, 0 < width l k p)
    (A : Diagram P Q l k h D a c) (x : ℕ → ℕ → Sample.Row)
    (read : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
      (D m p).records (x p (twist m))) :
    Matches P Q (good P l k h) D (width l k) x 0 l k := by
  refine ⟨fun _ _ => filter_subset _ _,?_,?_⟩
  · intro m hm p hp
    exact read _ hm p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  · intro m hm p hp
    obtain ⟨hp',hr⟩ := mem_filter.mp hp
    exact dim_score s.pool.basic hm (Int.toNat_of_nonneg (s.positive _ hp').le)
      (s.free _ hp') rfl (pos _ hp') hr (A _ hm _ hp' hr).align

#print axioms dim_score
#print axioms Diagram.matches
end
end FourSelmer.Pick

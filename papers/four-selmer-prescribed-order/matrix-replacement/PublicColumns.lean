import Borrowing

/-! Public data transfer the full greedy diagram, even across rows
whose affine values have completely different prime supports. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
open scoped Classical
variable {t U V p p' q i : ℕ} {l k : ℤ} {m : List ℕ} {A H J : Finset ℕ}

lemma aff_mod (hu : (U:ℤ) = l*p+k) (hv : (V:ℤ) = l*p'+k)
    (e : p%q = p'%q) : U%q = V%q := by
  apply Int.ofNat_inj.mp
  have he := congrArg (fun a : ℕ => (a:ℤ)) e
  simp only [Int.natCast_mod] at he
  rw [Int.natCast_mod,Int.natCast_mod,hu,hv,Int.add_emod,Int.add_emod (l*(p':ℤ)) k,
    Int.mul_emod,Int.mul_emod l (p':ℤ),he]

lemma entry_in (hi : i < m.length) : entry m i ∈ m := by
  rw [entry,dite_eq_left hi]
  exact List.getElem_mem _

lemma pos_congr (e : ∀ q ∈ m, U%q = V%q) :
    positivePositions U m = positivePositions V m := by
  apply filter_congr
  intro i hi
  have he := e _ (entry_in (mem_range.mp hi))
  rw [jacobiSym.mod_left' (show (U:ℤ) % entry m i = (V:ℤ) % entry m i by
    rw [←Int.natCast_mod,←Int.natCast_mod,he])]

lemma change_earlier {f g : ℕ → Vec} (he : ∀ j ∈ J, f j = g j)
    (hH : H ⊆ J) (hi : i ∈ J) : Earlier f H i ↔ Earlier g H i := by
  have aux (T : Finset ℕ) (ht : T ⊆ H) : (∑ j ∈ T, f j) = ∑ j ∈ T, g j :=
    sum_congr rfl (fun j hj => he j (hH (ht hj)))
  constructor
  · rintro ⟨T,hT,h,e⟩
    exact ⟨T,hT,h,(aux _ hT).symm.trans (e.trans (he _ hi))⟩
  · rintro ⟨T,hT,h,e⟩
    exact ⟨T,hT,h,(aux _ hT).trans (e.trans (he _ hi).symm)⟩

lemma piv_transfer (e : positivePositions U m = positivePositions V m)
    (he : ∀ j ∈ positivePositions U m, cols t U m j = cols t V m j) :
    piv t U m = piv t V m := by
  have d := piv_ok t U m
  have a := piv_ok t V m
  rw [← e] at a
  apply Pivots.unique _ a
  exact ⟨d.sub,fun i hi => mt (change_earlier he d.sub (d.sub hi)).mpr (d.keep i hi),
    fun i hi hn => (change_earlier he d.sub hi).mp (d.skip i hi hn)⟩

structure EqualData (t p p' U V : ℕ) (m : List ℕ) : Prop where
  pmod : ∀ q ∈ m, p%q = p'%q
  umod : ∀ q ∈ m, U%q = V%q
  W : positivePositions p m = positivePositions p' m
  J : positivePositions U m = positivePositions V m
  column : ∀ i < m.length, cols t U m i = cols t V m i
  pivots : piv t U m = piv t V m
  Y : free t U m = free t V m
  borrowed : ∀ A ⊆ free t U m, borrow t U m A = borrow t V m A

theorem public_data (hp : 0 < l*(p:ℤ)+k) (hp' : 0 < l*(p':ℤ)+k)
    (e : Same l k t m p p') :
    EqualData t p p' (affineValue l k p) (affineValue l k p') m := by
  let U := affineValue l k p
  let V := affineValue l k p'
  have hu : (U:ℤ) = l*p+k := Int.toNat_of_nonneg hp.le
  have hv : (V:ℤ) = l*p'+k := Int.toNat_of_nonneg hp'.le
  have h (q : ℕ) (hq : q ∈ m) : U%q = V%q := aff_mod hu hv (e q hq).1
  have hj := pos_congr h
  have hc (i : ℕ) (hi : i < m.length) : cols t U m i = cols t V m i :=
    congrArg pad (e _ (entry_in hi)).2
  have ha (i : ℕ) (hi : i ∈ positivePositions U m) :=
    hc i (mem_range.mp (mem_filter.mp hi).1)
  have hd := piv_transfer hj ha
  have hy : free t U m = free t V m := by rw [free,free,hj,hd]
  refine ⟨fun q he => (e q he).1,h,pos_congr (fun q he => (e q he).1),hj,hc,hd,hy,?_⟩
  intro A ht
  have ht' : A ⊆ free t V m := hy ▸ ht
  exact borrow_transfer ht ht' hd (fun i hi => ha i ((piv_ok _ _ _).sub hi))
    fun i hi => ha i (mem_sdiff.mp (ht hi)).1

#print axioms public_data
end
end FourSelmer.Pick

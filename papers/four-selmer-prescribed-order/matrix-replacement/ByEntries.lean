import SavedTape

/-! In this version the only arithmetic assertions about a Fourier
direction are properties and actual evaluations of its source and
target. The local roots, overlap, moving coefficient, labels and
integral representatives are all constructed. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Sample FourSelmer.NormGrid
namespace FourSelmer.Chart
noncomputable section
open scoped Classical
variable {h n : ℕ} {both : Prop} {l k : ℤ}

namespace Stage
variable (z : Stage n h)

structure Reading (both : Prop) (a : ReadingTable) (e : Ends z.r) (l k : ℤ)
    (q p : ℕ) : Prop where
  cop : p.Coprime q ∧ (affineValue l k p).Coprime q
  width : z.t p = z.y.1.val+1
  source : e.Qualified (z.y.1.val+1) l k p
  nz : e.I.Nonempty ∨ e.J.Nonempty
  jointly : e.I.Nonempty → e.J.Nonempty → both
  W : Sources.leftSign (z.f q p) z.i z.v = a.W h e.I p q
  Y : Sources.rightSign (z.f q p) z.i z.v =
    ∏ t ∈ insert q e.T, a.Y h e.J (affineValue l k p) t

def Reads (both : Prop) (a : ReadingTable) (l k : ℤ) : Prop :=
  z.PublicData l k ∧ z.Stable ∧ ∃ e : Ends z.r,
    ∀ q ∈ z.Q, ∀ p ∈ z.P, z.needed q p → z.Reading both a e l k q p

theorem toChart {a : ReadingTable} (hn : n+1 = 2*h) (d : Scope z.P z.Q l k h)
    (hr : z.r ∈ tuples n z.Q) (H : z.Reads both a l k) :
    Nonempty (ChartFormula both z.P z.Q z.G z.D z.t z.i z.v z.C z.y z.r l k) := by
  obtain ⟨pub,st,e,R⟩ := H
  let j := z.C.pos z.y
  let lab := z.label l k d.pool hr
  let row := e.row a d hr z.y j z.support lab
  have ht : ∀ p ∈ z.support, z.t p = z.y.1.val+1 :=
    z.project fun q hq p hp hu => (R q hq p hp hu).width
  refine ⟨⟨e.gate a d j,row,z.sub,fun _ hq _ hp hu => z.cover hq hp hu,?_,?_,?_⟩⟩
  · intro q hq p hp hu
    have hv := R q hq p (z.sub hp) hu
    have he : (affineValue l k p:ℤ) = l*p+k := Int.toNat_of_nonneg (d.positive p (z.sub hp)).le
    let _ : Fact q.Prime := ⟨(d.pool.basic q hq).1⟩
    exact ⟨⟨hu.1,(Gate.good_cast he).mpr hv.cop⟩,hv.W,
      hv.Y.trans (e.Y_eq a d hr z.y j z.support lab hu.1).symm⟩
  · intro q hq p hp p' hp' h1 h2 h3 hu
    exact z.determine d.pool hr ht pub st hq hp hp' h1 h2 h3 hu
  · intro hs
    have hq : ∀ p ∈ z.support, e.Qualified (z.y.1.val+1) l k p :=
      z.project fun q hq p hp hu => (R q hq p hp hu).source
    obtain ⟨p,hp⟩ := hs
    obtain ⟨hp',q,h,hu⟩ := mem_filter.mp (show p ∈ z.support from hp)
    have hv := R q h p hp' hu
    exact ⟨e.listed a d hr z.y j lab z.sub hq (label_count d.pool hn hr _ lab),
      e.computed a d hr z.y j lab hn z.sub hq hv.nz hv.jointly⟩

end Stage

def Entries (both : Prop) (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (h : ℕ) (l k : ℤ) : Prop :=
  ∃ a : ReadingTable, ∀ i v, v ≠ 0 → ∃ C : Cut (n+1) h, ∀ y, ∀ r ∈ tuples n Q,
    (Stage.mk P Q G D t i v C y r).Reads both a l k

lemma Entries.branched {P Q : Finset ℕ} {G : List ℕ → Finset ℕ} {D : Data (n+1)} {t : ℕ → ℕ}
    (e : Entries both P Q G D t h l k) (hn : n+1 = 2*h) (d : Scope P Q l k h) :
    Branched both P Q G D t h l k := by
  obtain ⟨a,H⟩ := e
  intro i v hv
  obtain ⟨C,W⟩ := H i v hv
  exact ⟨C,fun y r hr => (Stage.mk P Q G D t i v C y r).toChart hn d hr (W y r hr)⟩

theorem from_entries {both : Prop} {B : Finset ℕ} (hb : ∀ b ∈ B, b.Prime ∧ Odd b)
    {κ A : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hA : 1 ≤ A) (surf : both → Quad.Estimate A) (r : ℝ) :
    let M := 8 * ∏ b ∈ B, b
    letI : NeZero M := ⟨(modulus_conditions hb).1.ne'⟩
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let h := height κ X
      let Q := window (classes M B) h
      ∀ (n : ℕ) (_ : n+1 = 2*h) (P : Finset ℕ) (l k : ℤ),
      AffineSample B P l k A X → Supported B l k A X → (∀ p ∈ P, X ≤ A*p) →
      ∀ (G : List ℕ → Finset ℕ) (D : Data (n+1)) (t : ℕ → ℕ) (x : ℕ → ℕ → Row),
      Matches P Q G D t x 0 l k → Entries both P Q G D t h l k →
      labeledGap P (twists (n+1) Q) 0 l k t x
        ((C/(log X)^r + charge P Q G D) * ((P.card:ℝ)*(twists (n+1) Q).card)) := by
  obtain ⟨C,hC,H⟩ := from_branches hb hk hu hA surf r
  refine ⟨C,hC,?_⟩
  let _ : NeZero (8 * ∏ b ∈ B, b) := ⟨(modulus_conditions hb).1.ne'⟩
  filter_upwards [H,range_eventually hk hu hA] with X h z
  intro m Q n hn P l k ha u low G D t x hm hl
  exact h n hn P l k ha u G D t x hm (hl.branched hn (scope z ha u low rfl))

#print axioms Stage.toChart
#print axioms from_entries
end
end FourSelmer.Chart

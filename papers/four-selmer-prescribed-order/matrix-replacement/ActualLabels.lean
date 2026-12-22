import PairingTrace
import QuadTotal
/-! The group index is the image of the actual row labels. Choosing a
representative is only for reading metadata. The selected point and
its two norm equations are always taken from the original row. -/
open Finset Real FourSelmer.Replace FourSelmer.Chart
namespace FourSelmer.NormGrid
noncomputable section
open scoped Classical
variable {n h : ℕ} {X Y : ℝ} {Q : Finset ℕ} {y : Part (n+1) h}
  {w : Trace y} {e : Column y} {A : Type} {l k : ℤ}

abbrev RowKey (S : Finset ℕ) (key : ℕ → A) := ↥(S.image key)
namespace RowKey
variable {S : Finset ℕ} (key : ℕ → A)
def rep (j : RowKey S key) := Classical.choose (mem_image.mp j.property)
lemma ok (j : RowKey S key) : rep key j ∈ S ∧ key (rep key j) = j.val :=
  Classical.choose_spec (mem_image.mp j.property)

def atP (hne : S.Nonempty) (p : ℕ) : RowKey S key :=
  let i := if p ∈ S then p else hne.choose
  ⟨key i,mem_image.mpr ⟨i,by unfold i; split; assumption; exact hne.choose_spec,rfl⟩⟩

lemma here (hne : S.Nonempty) (p : ℕ) (hp : p ∈ S) :
    key (rep key (atP key hne p)) = key p := by
  rw [(ok key _).2]
  simp only [atP,ite_eq_left hp]

lemma separate : Function.Injective (fun i : RowKey S key => key (rep key i)) := by
  intro i j h
  simp only [(ok key i).2,(ok key j).2] at h
  exact Subtype.ext h
end RowKey

def labels (w : Trace y) := w.S.image w.lab
lemma in_labels {p : ℕ} (hp : p ∈ w.S) : w.lab p ∈ labels w :=
  mem_image.mpr ⟨p,hp,rfl⟩

/-- Assumptions on the fixed row list before choosing any Fourier
direction in the column. -/
structure Rows (w : Trace y) (g : Gate Q l k) (T : ℕ → ℕ → ℂ)
    (Y : ℝ) where
  size : (w.S.card:ℝ) ≤ Y
  labels_le : ((labels w).card:ℝ) ≤ cap h 171
  m : ℕ → ℕ
  eq : ∀ p ∈ w.S, (m p:ℤ) = l*p+k
  fac : ∀ p, p ∈ w.S → Factors (m p) (y.1.val+1)
  col : ∀ p (hp : p ∈ w.S), w.col p = (fac p hp).col
  moving : ∀ p ∈ w.S, w.moving p = g.mov T p

namespace Rows
variable {g : Gate Q l k} {T : ℕ → ℕ → ℂ}
  (b : Rows w g T Y)

def mask (e : Column y) (p : ℕ) := if hp : p ∈ w.S then (b.fac p hp).fac e else 1
lemma mask_eq (e : Column y) (p : ℕ) (hp : p ∈ w.S) : b.mask e p = (b.fac p hp).fac e :=
  dite_eq_left hp

def corr (e : Column y) (par : ℕ → Column y) (p : ℕ) := b.mask (e+par p) p
def U (e : Column y) (p : ℕ) := small (b.m p) (b.mask e p)
def sw (e : Column y) (p : ℕ) := swap (b.m p) (b.mask e p)

lemma remap (e : Column y) (p : ℕ) (hp : p ∈ w.S) :
    twistSign w e p = fun q => walsh e ((b.fac p hp).col q) * g.mov T p q := by
  funext q
  rw [twistSign,b.col p hp,b.moving p hp]

lemma udvd (e : Column y) (p : ℕ) (hp : p ∈ w.S) : b.U e p ∣ b.m p := by
  rw [U,b.mask_eq e p hp]
  exact small_dvd ((b.fac p hp).dvd e)
lemma upos (e : Column y) (p : ℕ) (hp : p ∈ w.S) : 0 < b.U e p :=
  Nat.pos_of_dvd_of_pos (b.udvd e p hp) (Nat.pos_of_ne_zero (b.fac p hp).free.ne_zero)
lemma usq (e : Column y) (p : ℕ) (hp : p ∈ w.S) : b.U e p ^ 2 ≤ b.m p := by
  rw [U,b.mask_eq e p hp]
  exact small_sq ((b.fac p hp).dvd e)

end Rows

/-- A deleted tuple with empty supporting set costs zero, even if there
are no admissible labels, roots or norm points for this tuple. -/
theorem no_rows (hw : w.S = ∅) (e : Column y) (Q : Finset ℕ) (X Y : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    Provided w Q X Y e := by
  let g : Grid w := {
    A := Unit
    Γ := Unit
    T := fun _ => ∅
    wt := fun _ _ => 0
    row := fun _ => ()
    point := fun _ => ()
    z := fun _ => 1
    lab := fun _ => w.lab 0
    χ := fun _ _ _ => 0
    addr := fun _ _ _ => 0
    err := fun _ => 0
    k := 10*h
    a := 0
    σ := 1/5 }
  refine ⟨g,?_,fun _ _ _ _ _ => Or.inl ?_⟩
  · constructor <;> simp [g,hw,rangeOK,hy] <;> first | positivity | norm_num
  · simp [g]
#print axioms RowKey.separate
#print axioms Rows.remap
#print axioms no_rows
end
end FourSelmer.NormGrid

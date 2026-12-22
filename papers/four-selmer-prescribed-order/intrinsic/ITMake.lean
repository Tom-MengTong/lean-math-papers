import ITIndex

/-! All rows admit such matrices. In particular, this construction
does not require the row to survive an analytic deletion. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Pick
variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}

def Reports (τ : QFinPlaces) (σ : QRealPlace) (ν : Bool) (l k : ℤ) (P Q : Finset ℕ)
    (n h : ℕ) (x : ℕ → ℕ → ℕ × ℕ) : Prop :=
  ∀ m p, Input P Q n h l k m p → x p (twist m) = dimensions τ σ ν l k p (twist m)

theorem LinkedRow.atlas
    (z : Scope P Q l k h) (hm : m ∈ tuples (n+1) Q)
    (s : RowSize l k p (twist m)) (r : LinkedRow l k p m)
    (a : Aligned (width l k p) p (affineValue l k p) m d)
    [(model ν l k p (twist m)).IsElliptic] :
    Nonempty (Atlas τ σ ν l k p m d) :=
  has_chart z hm s a (fun _ v => (r _ v).realize τ σ ν z.pool hm s)

theorem LinkedRow.presentation
    (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
    (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m))
    (r : LinkedRow l k p m) (ν : Bool) :
    ∃ d : Frame (n+1), ∀ τ σ,
      letI := s.nonsingular ν
      TangentRow τ σ ν l k p m d := by
  obtain ⟨B,e⟩ := compute_at n z old hp hm s ν
  refine ⟨lay (n+1) (width l k p) p (affineValue l k p) m B,fun τ σ => ?_⟩
  let _ := s.nonsingular ν
  obtain ⟨f⟩ := LinkedRow.atlas (τ:=τ) (σ:=σ) (ν:=ν) z hm s r e.aligned
  exact Computed.realize z old hp hm s e f

theorem Reports.realize
    (z : Scope P Q l k h) (old : Place.Old Q l k)
    (s : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, RowSize l k p (twist m))
    (r : ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, LinkedRow l k p m)
    {x : ℕ → ℕ → ℕ × ℕ} (e : Reports τ σ ν l k P Q (n+1) h x) :
    ∃ D : Data (n+1), HonestRows P Q h ν l k D ∧
      ∀ m ∈ tuples (n+1) Q, ∀ p ∈ P, Retained p (affineValue l k p) h m →
      (D m p).records (indexCode (x p (twist m))) := by
  obtain ⟨D,f⟩ := compute_rows z old s ν
  have a : Occurrences τ σ ν l k P Q (n+1) h :=
    fun m p i {_} _ v => (r m i.1 p i.2.1 _ v).realize τ σ ν z.pool i.1 (s _ i.1 _ i.2.1)
  have b := path_to_geometry z old s a f
  refine ⟨D,(TangentData.inverse z old s r b).2.2,?_⟩
  intro m hm p hp t
  rw [e _ _ ⟨hm,hp,t⟩]
  exact TangentData.readout z old s r b m hm p hp t

#print axioms LinkedRow.presentation
#print axioms Reports.realize
end FourSelmer.Pick

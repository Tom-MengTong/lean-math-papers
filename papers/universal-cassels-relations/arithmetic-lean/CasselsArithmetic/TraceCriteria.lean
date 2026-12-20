module

public import CasselsArithmetic.TraceFlag

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

theorem levels_zero (o : Old I) (b : J → Row) (f : ℕ → Row → F) (u : J → F) :
    levels o b f u = 0 ↔ ∀ i, (∑ j : Pick u, f (o.p i) (b j.val)) = 0 := by
  simp only [funext_iff,levels_at,Pi.zero_apply]

variable (c : ∀ i, Certified (b i) o.d) (w : ∀ i, covered o (b i))

include c w

theorem norm_test (u : J → F) : u ∈ (flag o b).J ↔
    Even (Fintype.card (Pick u)) ∧ ∃ t : ℤ, (∏ i : Pick u, (b i.val).N) = t^2 := by
  have e := norm_square (o := o) (b := active b u) (fun i => c i.val) (fun i => w i.val)
  unfold active at e
  rw [e]
  change total J u = 0 ∧ levels o b M u = 0 ↔ _
  rw [total_zero,levels_zero]
  rfl

theorem middle_test (u : J → F) : u ∈ (flag o b).J₀ ↔
    u ∈ (flag o b).J ∧ InField (active b u) 1 := by
  change u ∈ (flag o b).J ∧ levels o b orient u = 0 ↔ _
  apply and_congr_right
  intro a
  rw [middle (o := o) (b := active b u) (fun i => c i.val) (fun i => w i.val)
      ((norm_test c w u).mp a).2,levels_zero]
  rfl

theorem last_test (u : J → F) : u ∈ (flag o b).J₁ ↔
    u ∈ (flag o b).J₀ ∧ ∃ t : ℤ, (∏ i : Pick u, |(b i.val).W|) = t^2 := by
  have e := absolute_W (o := o) (b := active b u) (fun i => c i.val) (fun i => w i.val)
  unfold active at e
  rw [e]
  change u ∈ (flag o b).J₀ ∧ levels o b W u = 0 ↔ _
  rw [levels_zero]
  rfl

open Mixed
local notation "G" => AbsoluteGaloisGroup ℚ
variable {D : ℕ} {g : Closure} {r : Row} [(Xcurve r D).IsElliptic]
  (h : Good r D) (hg : g^2 = 5) (u : (flag o b).J)
  [∀ i, (Xcurve (active b u.val i) D).IsElliptic]
  (k : ∀ i, Good (active b u.val i) D)
  (R : Delta.Eight (Delta.rows h h hg)) (L : ∀ i, Delta.Eight (Delta.rows h (k i) hg))

theorem diagonal_read {σ : G} (e : σ g = g) {v : I → F}
    (a : ∀ i, Mixed.Reads σ (o.p i) (v i)) :
    test (Pnz h hg) (sumGap h hg k R L σ (T r D)) =
      ∑ i, levels o b orient u.val i * v i := by
  obtain ⟨ev,t,n⟩ := (norm_test c w _).mp u.property
  have m := read_diag (b := active b u.val) hg (fun i => c i.val)
    (fun i => w i.val) (z := t) n e a (on_split h hg k R L ev e).2
  simpa only [levels_at,H,active] using m

end Trace
end
end CasselsRelations.Arith

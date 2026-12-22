import GoodForm

/-! Eliminate the analytic partition and stability requirements in
Entries. One common reading table and one mixed table suffice. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n p q h : ℕ} {r : List ℕ} {l k : ℤ} {P Q : Finset ℕ}
  {D : Data (n+1)} {a : ReadingTable} {c : CrossTable}
  {i : Fin (n+1)} {v : Bits (Side (n+1))} {hh : 1 ≤ h} {y : Part (n+1) h}
  (d : Scope P Q l k h) (pos : ∀ p ∈ P, 0 < width l k p) (A : Diagram P Q l k h D a c)
  (hr : r ∈ tuples n Q)
include d pos A hr

theorem fixed_later :
    (stepAt P Q l k hh D i v y r).Stable := by
  intro p _ j w q h q' h'
  have z := in_use d pos A h.2.1
  have z' := in_use d pos A h'.2.1
  have s := shift ((mem_tuples _ _ _).mp hr).1 ((mem_tuples _ _ _).mp z.tuple).1
    rfl rfl z.label z'.label
  exact s.stable h.2.2.1 z.law.align z'.law.align z.law.inside z'.law.inside h.2.2.2 h'.2.2.2

theorem actual_read (hv : v ≠ 0) (hu : (stepAt P Q l k hh D i v y r).needed q p) :
    (stepAt P Q l k hh D i v y r).Reading True a (ends r y i v) l k q p := by
  have z := in_use d pos A hu
  have e := identify ((mem_tuples _ _ _).mp hr).1 ((mem_tuples _ _ _).mp z.tuple).1
    rfl z.law.align z.dir z.label
  have hs := e.signs z.law.inside z.dir
  have hc := on_tuple z.ret ((insertion hr (moving i y) q).mem_iff.mpr List.mem_cons_self)
  refine ⟨hc,z.label.size,?_,e.nz hv,fun _ _ => trivial,hs.1,hs.2⟩
  change (ends r y i v).Qualified (y.1.val+1) l k p
  rw [←z.label.size]
  exact e.qualified z.law.align z.dir (pairwise_distinct d.pool.basic z.tuple) rfl z.ret

omit hr in
theorem Diagram.entries (hh : 1 ≤ h) :
    Entries True P Q (good P l k h) D (width l k) h l k := by
  refine ⟨a,fun i v hv => ⟨cut l k hh i v,fun y r hr => ?_⟩⟩
  exact ⟨public_part (i:=i) (v:=v) (hh:=hh) (y:=y) (r:=r) d pos A,
    fixed_later (i:=i) (v:=v) (hh:=hh) (y:=y) d pos A hr,ends r y i v,
    fun _ _ _ _ hu => actual_read (hh:=hh) (i:=i) (y:=y) d pos A hr hv hu⟩

#print axioms fixed_later
#print axioms actual_read
#print axioms Diagram.entries
end
end FourSelmer.Pick

module

public import CasselsArithmetic.Comparison
public import CasselsRelations.Transfer

@[expose] public section
/-! Compatibility with the exact representatives from stage B. -/
namespace CasselsRelations.Arith
open Primes CasselsRelations.Frame
noncomputable section
variable {D : ℕ} {r : Row} {J : Type} [Fintype J]

def checks (h : Good r D) (q : J → ℕ) (w : J → F) (a c : F) : Prop :=
  (if c = 0 then 0 < (scalar q a 0 w : ℝ) ∧ atTwoTarget (scalar q a 0 w)
   else atTwoSource (scalar q a 0 w)) ∧
  IsSquare (scalar q a 0 w : ℚ_[5]) ∧
  (∀ (p : ℕ) [Fact p.Prime], (∀ j, p ≠ q j) → IsUnit (scalar q a 0 w : ℤ_[p])) ∧
  pointTests h q w a c

variable {I : Type} [Fintype I] {n : ℕ} {o : Old I} {L : Tail n I} {f : Site n I → ℕ}

theorem coordinates (h : Good r D) (s : Aligned o L f D) (w : Column n I) (a : F) :
    (checks h f w a 0 ↔ a = 0 ∧ ∃! v : Vec n, w = embed L (v,0)) ∧
    (checks h f w a 1 ↔ a = dot (eps ∘ f) w ∧ ∃! k : Vec n, w = embed L (0,k)) := by
  obtain ⟨u,t⟩ := from_aligned s
  have eq (c) : checks h f w a c ↔ scalarTests D f w a c := by
    rw [checks,scalarTests,pointTests_iff h t]
  rw [eq,eq,(all_places s w a).1,(all_places s w a).2]
  constructor
  · refine and_congr_right fun _ => ⟨?_,fun e => e.exists⟩
    rintro ⟨v,e⟩
    exact ⟨v,e,fun _ e' => congrArg Prod.fst (embed_inj L (e'.symm.trans e))⟩
  · refine and_congr_right fun _ => ⟨?_,fun e => e.exists⟩
    rintro ⟨v,e⟩
    exact ⟨v,e,fun _ e' => congrArg Prod.snd (embed_inj L (e'.symm.trans e))⟩

theorem representatives (h : Good r D) (s : Aligned o L f D) (z : ℤ) :
    ((∃ w a, checks h f w a 0 ∧ scalar f a 0 w = z) ↔ ∃ v, targetRep f L v = z) ∧
    ((∃ w a, checks h f w a 1 ∧ scalar f a 0 w = z) ↔ ∃ k, sourceRep f L k = z) := by
  constructor
  · constructor
    · rintro ⟨w,a,t,rfl⟩
      obtain ⟨rfl,⟨v,rfl,_⟩⟩ := (coordinates h s w a).1.mp t
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      refine ⟨embed L (v,0),0,?_,rfl⟩
      obtain ⟨_,t⟩ := from_aligned s
      rw [checks,pointTests_iff h t]
      exact (all_places s _ _).1.mpr ⟨rfl,v,rfl⟩
  · constructor
    · rintro ⟨w,a,t,rfl⟩
      obtain ⟨rfl,⟨k,rfl,_⟩⟩ := (coordinates h s w a).2.mp t
      exact ⟨k,rfl⟩
    · rintro ⟨k,rfl⟩
      refine ⟨embed L (0,k),dot (eps ∘ f) (embed L (0,k)),?_,rfl⟩
      obtain ⟨_,t⟩ := from_aligned s
      rw [checks,pointTests_iff h t]
      exact (all_places s _ _).2.mpr ⟨rfl,k,rfl⟩

end
end CasselsRelations.Arith

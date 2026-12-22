import RMSafe
import RMCommon
import MixedRead
/-! Specialize the loss to the actual fixed rational point for a tuple.
Record the two masks and the mixed-table identity at an integer. -/
open Finset FourSelmer.Replace FourSelmer.Pick FourSelmer.NormGrid
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
namespace FourSelmer.Diag
variable {n h p a : ℕ} {l k : ℤ} {Q : Finset ℕ} {m : List ℕ} {ν : Bool}

abbrev Panel := ∀ a : ℕ, Entry a
def panel (ν : Bool) (l k : ℤ) (m : List ℕ) : Panel := fun a =>
  if h : a.Prime then
    letI : Fact a.Prime := ⟨h⟩
    residue (splitBase ν k m a) l k
  else ⟨fun _ => False,fun _ => False,fun _ => 0⟩

def constants (ν : Bool) (k : ℤ) (m : List ℕ) (a q : ℕ) : Bit :=
  if h : a.Prime then
    letI : Fact a.Prime := ⟨h⟩
    Place.constantTerm (splitBase ν k m a) choices q
  else 0

theorem panel_rich (H : Pool8 h Q) (old : Place.Old Q l k)
    (hm : m ∈ tuples n Q) (ha : a ∈ m.toFinset) (hb : 34 ≤ a) [NeZero a] :
    Rich (panel ν l k m a) := by
  have hq := Place.from_tuple hm ha
  have pp := (H.basic _ hq).1
  let _ : Fact a.Prime := ⟨pp⟩
  have hi := singleton_subset_iff.mpr hq
  have hn := singleton_nonempty a
  have h2 : a ≠ 2 := by omega
  have hs := old.haveK _ hi hn
  obtain ⟨hl,hL⟩ := safe_chi h2 (old.haveL _ hi hn)
  obtain ⟨hk,hK⟩ := safe_chi h2 hs
  have h1 := (safe_chi (l:=(-1)) h2 (by simpa using (Place.Safe.pos.minus H hi hn))).2
  rw [panel,dite_eq_left pp]
  exact rich hb hl hk hL hK (by simpa using h1) _
    (scaled_local H hm ha ((sign_safe H hi hn ν).mul hs)).2

lemma mask (pp : a.Prime) (p : ℕ) (pos : 0 < l*(p:ℤ)+k) (ν : Bool) (m : List ℕ) :
    ((panel ν l k m a).row p ↔ jacobiSym (p:ℤ) a = 1) ∧
    ((panel ν l k m a).col p ↔ jacobiSym (affineValue l k p:ℤ) a = 1) := by
  let _ : Fact a.Prime := ⟨pp⟩
  have e : ((affineValue l k p:ℤ):ZMod a) = l*(p:ZMod a)+k := by
    rw [show (affineValue l k p:ℤ) = l*(p:ℤ)+k from Int.toNat_of_nonneg pos.le]
    push_cast; rfl
  rw [panel,dite_eq_left pp]
  change (chi a p = 1 ↔ _) ∧ (chi a (l*(p:ZMod a)+k) = 1 ↔ _)
  rw [←e,←Int.cast_natCast,symbol_res,symbol_res]
  simp [symbol]

theorem formal (pp : a.Prime) (J : Finset ℕ) (p : ℕ) :
    mixTable ν l k m a J (p%a) = ∑ q ∈ J,
      (constants ν k m a q + if a = q then (panel ν l k m a).diag p else 0) := by
  let _ : Fact a.Prime := ⟨pp⟩
  rw [mixTable,dite_eq_left pp,rel_mod,Place.code_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [constants,panel,dite_eq_left pp,relP,coordP,residue,Int.cast_mul,Int.cast_neg,
    Int.cast_natCast]

#print axioms panel_rich
#print axioms mask
#print axioms formal
end FourSelmer.Diag

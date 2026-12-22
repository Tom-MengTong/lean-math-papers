import ByEntries

/-! Arbitrary bounded observables of the two alternating blocks. Dependence
on the ordered tuple, width, residue, all columns and the public frame
(including the mixed map) is unrestricted. There is no free p argument. -/
open Finset FourSelmer.Flip FourSelmer.Reduction FourSelmer.Replace
  FourSelmer.NormGrid FourSelmer.TestLaw
noncomputable section
namespace FourSelmer.Chart.Observe
variable {h n : ℕ} {l k : ℤ} {Q : Finset ℕ} {m : List ℕ} {s p p' : ℕ}

abbrev Test (n : ℕ) :=
  (m : List ℕ) → (s : ℕ) → ℕ → (Fin m.length → Bits (Fin s)) →
    (d : Public n) → Ax d.a × Ax d.b → ℂ
def bounded (u : Test n) := ∀ m s x f d A, ‖u m s x f d A‖ ≤ 1

def cols (l k : ℤ) (m : List ℕ) (s p : ℕ) :=
  fun j : Fin m.length => bitsAt s (affineValue l k p) (m.get j)

theorem address (hq : Pool8 h Q) (hm : m ∈ tuples n Q) (he : Same l k s m p p') :
    p % twist m = p' % twist m ∧ cols l k m s p = cols l k m s p' := by
  refine ⟨?_, funext fun j => (he _ (List.get_mem _ _)).2⟩
  change Nat.ModEq (twist m) p p'
  rw [Nat.modEq_iff_dvd]
  change ((∏ q ∈ m.toFinset, q : ℕ) : ℤ) ∣ _
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime ?_ fun q hq => Nat.modEq_iff_dvd.mp
    (he _ (List.mem_toFinset.mp hq)).1
  intro a ha b hb hab
  exact ((Nat.coprime_primes (hq.in_tuple hm a ha).1 (hq.in_tuple hm b hb).1).mpr hab).isCoprime

variable (u : Test n)
def see (d : Public n) (z : Tape n) := decode d.i d.j z
def probe (l k : ℤ) (m : List ℕ) (s p : ℕ) (d : Public n) (z : Tape n) : ℂ :=
  u m s (p % twist m) (cols l k m s p) d (see d z)
def readout (l k : ℤ) (t : ℕ → ℕ) (D : Data n) (m : List ℕ) (p : ℕ) :=
  probe u l k m (t p) p (D m p).view

def uniform {a b : ℕ} (f : Ax a × Ax b → ℂ) : ℂ :=
  let _ := Fintype.ofFinite (Al a)
  let _ := Fintype.ofFinite (Al b)
  let _ := Fintype.ofEquiv (Al a) (matrices (Pi.basisFun F (Fin a))).symm
  let _ := Fintype.ofEquiv (Al b) (matrices (Pi.basisFun F (Fin b))).symm
  mean (fun U => mean (fun V => f (U,V)))

def gap (l k : ℤ) (m : List ℕ) (s p : ℕ) (d : Frame n) : ℂ :=
  let f := u m s (p % twist m) (cols l k m s p) d.view
  f (first d.B,second d.B) - uniform f

lemma recover (l k : ℤ) (m : List ℕ) (s p : ℕ) (d : Frame n) :
    probe u l k m s p d.view d.data - mean (probe u l k m s p d.view) =
      gap u l k m s p d := by
  refine congrArg₂ (· - ·) ?_ ?_
  · exact congrArg (u m s (p % twist m) (cols l k m s p) d.view)
      (decode_write d.left d.right (first d.B) (second d.B))
  · let _ := Fintype.ofFinite (Al d.a)
    let _ := Fintype.ofFinite (Al d.b)
    let _ := Fintype.ofEquiv (Al d.a) (matrices (Pi.basisFun F (Fin d.a))).symm
    let _ := Fintype.ofEquiv (Al d.b) (matrices (Pi.basisFun F (Fin d.b))).symm
    exact decode_mean d.left d.right (u m s (p % twist m) (cols l k m s p) d.view)

#print axioms address
#print axioms recover
end FourSelmer.Chart.Observe

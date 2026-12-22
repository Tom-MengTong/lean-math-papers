import EndpointsFixed

/-! No reference to the deletion, the partition or the row averages:
the two internal readings are evaluations on a single marked form.
The zero-side cases follow directly from bilinearity. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t U p q h : ℕ} {m r : List ℕ} {i : Fin (n+1)}
  {v : Bits (Side (n+1))} {w : Side (n+1)} {d : Frame (n+1)}
  {e : Ends r} {a : ReadingTable}

def point (t U : ℕ) (m : List ℕ) (i : Fin (n+1)) :=
  entry m (atIndex (n+1) (piv t U m) i)
def wPrimes (t U : ℕ) (m : List ℕ) (v : Bits (Fin (n+1))) :=
  primes m (chosenSet (piv t U m) v)
def yPrimes (t U : ℕ) (m : List ℕ) (v : Bits (Fin (n+1))) :=
  primes m (completed t U m (chosenSet (piv t U m) v))
def extras (t U : ℕ) (m : List ℕ) (i : Fin (n+1)) :=
  primes m (borrow t U m {atIndex (n+1) (piv t U m) i})

structure Internal (a : ReadingTable) (h t p U : ℕ) (m : List ℕ)
    (d : Frame (n+1)) : Prop where
  W : ∀ i u, OnSide d.left i u → u ≠ 0 →
    sgn ((first d.B).val (src d.left u) (dst d.left i)) =
      a.W h (wPrimes t U m u) p (point t U m i)
  Y : ∀ i u, OnSide d.right i u → u ≠ 0 →
    sgn ((second d.B).val (src d.right u) (dst d.right i)) =
      ∏ b ∈ insert (point t U m i) (extras t U m i), a.Y h (yPrimes t U m u) U b

lemma left_empty (hv : L v = 0) : Sources.leftSign d i v = 1 := by
  rw [Sources.leftSign,hv,show src d.left 0 = 0 by rfl]
  simp

lemma right_empty (hv : R v = 0) : Sources.rightSign d i v = 1 := by
  rw [Sources.rightSign,hv,show src d.right 0 = 0 by rfl]
  simp

theorem Identifies.signs (eq : Identifies e t U m i v q)
    (H : Internal a h t p U m d) (hv : live d i v) :
    Sources.leftSign d i v = a.W h e.I p q ∧
    Sources.rightSign d i v = ∏ b ∈ insert q e.T, a.Y h e.J U b := by
  constructor
  · rw [eq.W,←eq.current]
    by_cases hn : L v = 0
    · simp [left_empty hn,hn,primes]
    exact H.W i _ (split_live hv).1 hn
  · rw [eq.Y,eq.extra,←eq.current]
    by_cases hn : R v = 0
    · simp [right_empty hn,hn,primes,completed]
    rw [target,ite_eq_right hn]
    exact H.Y i _ (split_live hv).2 hn

lemma sgn_inj : Function.Injective sgn := by
  intro x y
  rcases bit_zero_or_one x with rfl|rfl <;> rcases bit_zero_or_one y with rfl|rfl <;>
    norm_num

lemma live_one (hu : active d i w) : live d i (Pi.single w 1) := by
  intro j hj
  by_cases e : j = w
  · exact e.symm ▸ hu
  exact False.elim (hj (Pi.single_eq_of_ne e 1))

lemma single_phase (hu : active d i w) :
    sgn (d.data i w) =
      Sources.leftSign d i (Pi.single w 1) * Sources.rightSign d i (Pi.single w 1) :=
  ((walsh_single _ _).symm.trans (walsh_swap _ _)).trans (direction_phase (live_one hu))

#print axioms Identifies.signs
#print axioms single_phase
end
end FourSelmer.Pick

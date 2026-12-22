import SignedCurve

/-! A second prime may be any prime of the squarefree affine value
not dividing the twist. Record that fact in addition to the parity matrix. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Pick
variable {p d r : ℕ} {l k : ℤ}

structure Pivotal (ν : Bool) (l k : ℤ) (p d r : ℕ) : Prop where
  prime : r.Prime
  divides : r ∣ affineValue l k p
  out : ¬ r ∣ d
  left : padicValRat p (-(2*(d:ℚ)*leftShift ν l p)) = 1
  right : padicValRat p (2*(d:ℚ)*rightShift ν l k p) = 0
  lower : padicValRat r (2*(d:ℚ)*rightShift ν l k p) = 1

lemma RowSize.pivotal_at (s : RowSize l k p d) (ν : Bool)
    (hr : r.Prime) (hn : r ∣ affineValue l k p) (hd : ¬ r ∣ d) :
    Pivotal ν l k p d r := by
  obtain ⟨_,_,h₁,h₂,_⟩ := Family.triangular s.prime s.p2 s.nonzero s.small s.smallN
    s.free s.odd s.lp s.np (left_cases ν l p) (right_cases ν l k p)
  refine ⟨hr,hn,hd,h₁,h₂,?_⟩
  have hr2 : ¬ r ∣ 2 := fun h => s.odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h ▸ hn)
  have h0 : 2*d ≠ 0 := mul_ne_zero (by decide) s.nonzero
  have hsd : ¬ r ∣ 2*d := fun e => (hr.dvd_mul.mp e).elim hr2 hd
  have h : 2*(d:ℚ)*rightShift ν l k p = ↑(2*d*affineValue l k p) ∨
      2*(d:ℚ)*rightShift ν l k p = -↑(2*d*affineValue l k p) := by
    rcases right_cases ν l k p with e|e
    · left; rw [e]; push_cast; ring
    · right; rw [e]; push_cast; ring
  rw [Family.val_sign r h,Nat.multiplicity_eq_factorization hr,
    Nat.factorization_mul h0 s.free.ne_zero,
    Finsupp.add_apply,← Nat.multiplicity_eq_factorization hr,
    multiplicity_eq_zero_of_not_dvd hsd,
    Nat.factorization_eq_one_of_squarefree s.free hr hn]
  norm_num

lemma RowSize.pivotal (s : RowSize l k p d) (ν : Bool) :
    ∃ r, Pivotal ν l k p d r := by
  obtain ⟨r,hr,h,h'⟩ := Family.fresh_prime s.nonzero s.smallN s.free
  exact ⟨r,s.pivotal_at ν hr h h'⟩

#print axioms RowSize.pivotal
end FourSelmer.Pick

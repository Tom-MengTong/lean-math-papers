import LCOdd
import LCLift

/-! Local solubility at every odd prime of distinct reductions, for any
integral triple of units with square norm modulo the prime. -/
open FourSelmer.Place FourSelmer.Place.Cover
noncomputable section
namespace FourSelmer.Family.Residue
variable {p : ℕ} [Fact p.Prime] {a b c U V : ℤ}

lemma two_unit (hp : p ≠ 2) : (2:ZMod p) ≠ 0 := by
  have h : ¬p ∣ 2 := fun e => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp e)
  simpa using mt (CharP.cast_eq_zero_iff (ZMod p) p 2).mp h

theorem good (hp : p ≠ 2) (hu : (U:ZMod p) ≠ 0) (hv : (V:ZMod p) ≠ 0)
    (hs : (U:ZMod p)+V ≠ 0) (ha : (a:ZMod p) ≠ 0)
    (hb : (b:ZMod p) ≠ 0) (hc : (c:ZMod p) ≠ 0)
    (h : IsSquare ((a:ZMod p)*b*c)) :
    Nonempty (Sol (U:ℚ_[p]) V a b c) := by
  obtain ⟨s⟩ := odd_sol (two_unit hp) hu hv hs ha hb hc h
  by_cases ht : s.t = 0
  · obtain ⟨⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ := chart_zero ha hb hc h s ht
    have aux {d : ℤ} (hd : (d:ZMod p) ≠ 0) {w : ZMod p} (hw : 1 = d*w^2) :
        ∃ r : ℚ_[p], 1 = d*r^2 := by
      simpa only [Int.cast_one] using up hp hd (u:=1) (by simp) (x:=w) (by rw [Int.cast_one,hw])
    obtain ⟨i',hi'⟩ := aux ha hi
    obtain ⟨j',hj'⟩ := aux hb hj
    obtain ⟨k',hk'⟩ := aux hc hk
    exact ⟨infinity _ _ hi' hj' hk'⟩
  obtain ⟨x,i,j,k,hi,hj,hk⟩ := chart_one s ht
  obtain ⟨r,hr,hr₀,hr₁,hr₂⟩ := lift_affine hu hv hs x
  obtain ⟨i',hi'⟩ := up hp ha (u:=r) (by rwa [hr]) (x:=i) (hr.trans hi)
  obtain ⟨j',hj'⟩ := up hp hb (u:=r+U) (by rwa [Int.cast_add,hr]) (x:=j)
    (by rw [Int.cast_add,hr,hj])
  obtain ⟨k',hk'⟩ := up hp hc (u:=r-V) (by rwa [Int.cast_sub,hr]) (x:=k)
    (by rw [Int.cast_sub,hr,hk])
  rw [Int.cast_add] at hj'
  rw [Int.cast_sub] at hk'
  exact ⟨affine hi' hj' hk'⟩

#print axioms good
end FourSelmer.Family.Residue

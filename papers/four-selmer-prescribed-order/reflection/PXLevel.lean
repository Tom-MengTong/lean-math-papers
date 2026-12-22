import PXCover
import NDLevel

/-! Enlarge the old set once for the differences of the three roots.
The primes dividing a variable twist are not part of this level. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical Filter FourSelmer.Sieve
namespace FourSelmer.Signed
open Patch ScalarPatch

theorem squarefree_norm {d : ℤ} (h : Squarefree d) (p : ℕ) [hp : Fact p.Prime] :
    ‖(d:ℚ_[p])‖ = 1 ∨ ‖(d:ℚ_[p])‖ = ‖(p:ℚ_[p])‖ := by
  by_cases k : p ∣ d.natAbs
  · right
    have v := Int.squarefree_natAbs.mpr h
    obtain ⟨m,hm⟩ := k
    rw [hm,Nat.squarefree_mul_iff] at v
    rw [← int_norm_eq,hm,Nat.cast_mul,norm_mul,nat_norm v.1,mul_one]
  exact Or.inl (int_norm (hp.out.coprime_iff_not_dvd.mpr k))

variable {W : WeierstrassCurve ℚ}

def Clean (B : ℕ) (u v w : ℚˣ) : Prop :=
  ∀ p : Nat.Primes, ¬ p.val ∣ B → unitAt p u ∧ unitAt p v ∧ unitAt p w

theorem enlarge (W : WeierstrassCurve ℚ) [W.IsElliptic] (u v w : ℚˣ) :
    ∃ B, Level B ∧ Old.Outside W B ∧ Clean B u v w := by
  obtain ⟨P,i,j,k⟩ := ((eventually_supported u).and
    ((eventually_supported v).and (eventually_supported w))).exists
  let N := Old.level W * num P
  let M := ∏ p ∈ N.primeFactors, p
  have n : N ≠ 0 := mul_ne_zero (Old.allowed W).sf.ne_zero (positive P).ne'
  have a (p : ℕ) (hp : p.Prime) (e : p ∣ N) : p ∣ M :=
    Finset.dvd_prod_of_mem (fun x => x) (Nat.mem_primeFactors.mpr ⟨hp,e,n⟩)
  have z (p : ℕ) (hp : p.Prime) (m : p ∣ Old.level W) : p ∣ M :=
    a p hp (m.trans (dvd_mul_right _ _))
  refine ⟨M,⟨Nat.squarefree_prod_primeFactors _,z 2 Nat.prime_two (Old.allowed W).even⟩,?_,?_⟩
  · intro p hp t
    exact Old.outside W p (mt (z p hp.out) t)
  intro p t
  have h : p ∉ P := fun g => t (a _ p.property
    ((Finset.dvd_prod_of_mem Subtype.val g).trans (dvd_mul_left (num P) (Old.level W))))
  exact ⟨i p h,j p h,k p h⟩

#print axioms squarefree_norm
#print axioms enlarge
end FourSelmer.Signed

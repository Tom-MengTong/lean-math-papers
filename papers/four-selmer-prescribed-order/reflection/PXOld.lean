import PXSplit
import PXFinite
import PXSum
import PYContact

/-! At a fixed old prime two twists in the same local squareclass
give exactly the same first-coordinate image. No good-reduction or oddness
assumption at these primes is used. -/
noncomputable section
open CasselsRelations.Arith Classical TauCeti FourSelmer.Flip FourSelmer.Twist
namespace FourSelmer.Signed
open Patch
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 90000

variable {m n : ℤ} (a : Squarefree m) (b : Squarefree n)

lemma divide_square {K : Type} [Field K] [CharZero K] (g : m ≠ 0)
    (s : IsSquare ((m:K)*n)) : IsSquare ((n:K)/(m:K)) := by
  have w := s.mul (IsSquare.sq (m:K)⁻¹)
  have d : (m:K) ≠ 0 := Int.cast_ne_zero.mpr g
  rw [show (m:K)*n*(m:K)⁻¹ ^ 2 = (n:K)/m by field_simp] at w
  exact w

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e : ℚ} {u v : ℚˣ}
  (r : Roots (FourSelmer.Twist.model W (1:ℚ)) e u.val v.val) (h : Full W) (ρ : Places)

def localRank (p : Nat.Primes) : F :=
  (width ((r.scaled_by m a).basis (twisted h m)) ρ (fp p) : F)

theorem at_old (p : Nat.Primes) [Fact p.val.Prime]
    (sq : IsSquare ((m:ℚ_[p.val])*n)) :
    localRank a r h ρ p = localRank b r h ρ p ∧
    bit p (u*v) (signedUnit m a*signedUnit n b) = 0 := by
  obtain ⟨x,i,y,z⟩ := ratio (a:=u.val) (b:=v.val) a.ne_zero b.ne_zero
    (divide_square a.ne_zero sq)
  have t := ((r.scaled_by m a).basis_aligned (twisted h m)).base (ρ (fp p))
  have s := ((r.scaled_by n b).basis_aligned (twisted h n)).base (ρ (fp p))
  constructor
  · have l := equal_project t s i y z
    unfold localRank width
    rw [l]
  have w : atV (fp p) (signedUnit m a*signedUnit n b) = 0 := by
    apply (scalar_zero _).mpr
    change IsSquare (algebraMap ℚ ℚ_[p.val] ((m:ℚ)*(n:ℚ)))
    rw [map_mul,map_intCast,map_intCast]
    exact sq
  rw [bit,w,pair_comm,pair_zero]

theorem at_other (p : Nat.Primes) {B : ℕ} (L : Sieve.Level B)
    {w : ℚˣ} (t : Clean B u v w) (g : w.val = v.val-u.val) (j : ¬ p.val ∣ B) :
    localRank a r h ρ p = 1 + bit p (u*v) (signedUnit m a) := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact at_fresh a r h ρ (p:=p.val) (fun i => j (i.symm ▸ L.even)) t g j

theorem sum_finite {B : ℕ} (L : Sieve.Level B) {w : ℚˣ}
    (t : Clean B u v w) (g : w.val = v.val-u.val)
    (q : Reflection.OldSame B m n) (i : 0 < (u:ℚ)) (j : 0 < (v:ℚ)) :
    ∀ᶠ P : Finset Nat.Primes in Filter.atTop,
      ∑ p ∈ P, localRank a r h ρ p = ∑ p ∈ P, localRank b r h ρ p := by
  filter_upwards [Filter.eventually_ge_atTop ({twoPrime} : Finset Nat.Primes),
    eventually_supported (u*v),eventually_supported (signedUnit m a*signedUnit n b)]
    with P l d f
  apply equal_sum (l (Finset.mem_singleton_self _)) d f (show 0 < (u*v:ℚˣ).val from mul_pos i j)
  intro p
  let _ : Fact p.val.Prime := ⟨p.property⟩
  by_cases e : p.val ∣ B
  · exact Or.inl (at_old a b r h ρ p (q _ e))
  exact Or.inr ⟨at_other a r h ρ p L t g e,at_other b r h ρ p L t g e⟩

#print axioms sum_finite
end FourSelmer.Signed

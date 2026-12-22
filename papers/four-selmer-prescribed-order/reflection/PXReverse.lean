import PXOld
import PXReal

/-! The pointwise parity change at opposite signs, directly on
the Kummer groups in the path. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical TauCeti FourSelmer.Flip FourSelmer.Twist Module
namespace FourSelmer.Signed
open Patch
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (h : Full W) (ρ : Places)
    {e : ℚ} {u v : ℚˣ} (r : Roots (FourSelmer.Twist.model W (1:ℚ)) e u.val v.val)

theorem real_plus (i : 0 < (u:ℚ)) (j : 0 < (v:ℚ)) {d : ℤ} (hd : Squarefree d)
    (s : 0 < d) :
    width ((r.scaled_by d hd).basis (twisted h d)) ρ .real = 0 := by
  have k := ((r.scaled_by d hd).basis_aligned (twisted h d)).base (ρ .real)
  have : ((family W d)⁄ℝ).IsElliptic := fiber_elliptic (family W d) .real
  apply real_positive (X:=(family W d)⁄ℝ) k
  · change 0 < algebraMap ℚ ℝ ((d:ℚ)*u.val)
    rw [to_real]
    exact_mod_cast mul_pos (show (0:ℚ) < d from by exact_mod_cast s) i
  change 0 < algebraMap ℚ ℝ ((d:ℚ)*v.val)
  rw [to_real]
  exact_mod_cast mul_pos (show (0:ℚ) < d from by exact_mod_cast s) j

theorem real_minus (i : 0 < (u:ℚ)) {d : ℤ} (hd : Squarefree d) (s : d < 0) :
    width ((r.scaled_by d hd).basis (twisted h d)) ρ .real = 1 := by
  have k := ((r.scaled_by d hd).basis_aligned (twisted h d)).base (ρ .real)
  have : ((family W d)⁄ℝ).IsElliptic := fiber_elliptic (family W d) .real
  apply real_negative (X:=(family W d)⁄ℝ) k
  change algebraMap ℚ ℝ ((d:ℚ)*u.val) < 0
  rw [to_real]
  exact_mod_cast mul_neg_of_neg_of_pos (show (d:ℚ) < 0 from by exact_mod_cast s) i

def measured (W : WeierstrassCurve ℚ) (d : ℤ) : Walk.Path :=
  fun _ => sizeTwo (family W d)

include h r in
theorem reverse (i : 0 < (u:ℚ)) (j : 0 < (v:ℚ)) {B : ℕ}
    (L : Sieve.Level B) {w : ℚˣ} (t : Clean B u v w) (g : w.val = v.val-u.val) :
    Reflection.Reverses B (measured W) := by
  let τ := chosenPlaces
  intro m n a b x y q e'
  have f := sum_finite a b r h τ L t g q i j
  have z := parity_formula _ τ _
    ((r.scaled_by m a).basis_aligned (twisted h m))
  have z' := parity_formula _ τ _
    ((r.scaled_by n b).basis_aligned (twisted h n))
  obtain ⟨P,F0,F1,F2⟩ := (f.and (z.and z')).exists
  rw [real_plus h τ r i j a x,Nat.cast_zero,add_zero] at F1
  rw [real_minus h τ r i b y,Nat.cast_one] at F2
  unfold measured at e'
  unfold localRank at F0
  rw [e',F0] at F1
  exact one_ne_zero (add_left_cancel ((add_right_cancel (F2.trans F1.symm)).trans (add_zero _).symm))

theorem reversing_level (W : WeierstrassCurve ℚ) [W.IsElliptic] (g : Full W) :
    ∃ B, Sieve.Level B ∧ Old.Outside W B ∧ Reflection.Reverses B (measured W) := by
  obtain ⟨e,a,b,q,i,j⟩ := choose_roots g
  let u := Units.mk0 a q.left
  let v := Units.mk0 b q.right
  let w := Units.mk0 (b-a) (sub_ne_zero.mpr (Ne.symm q.diff))
  obtain ⟨B,L,z,k⟩ := enlarge W u v w
  exact ⟨B,L,z,reverse g (u:=u) (v:=v) q i j L k rfl⟩

#print axioms reverse
#print axioms reversing_level
end FourSelmer.Signed

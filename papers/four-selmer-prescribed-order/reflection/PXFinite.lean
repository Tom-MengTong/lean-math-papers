import PXLevel
import PXOdd
import PXSplit
import PXTotal

/-! Outside a fixed finite set, one symbol suffices for every twist,
including primes of good reduction and primes dividing the twist. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical TauCeti Module
open FourSelmer.Flip FourSelmer.Twist
namespace FourSelmer.Signed
open Patch
set_option synthInstance.maxHeartbeats 110000
set_option maxHeartbeats 1100000

lemma cast_bit (x : F) :
    ((if x = 0 then 1 else 2 : ℕ):F) = 1 + x := by
  fin_cases x <;> decide

variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ℚ_[p]

theorem away_rank {X : WeierstrassCurve K} [X.IsElliptic] {e a b : K}
    {D : Flat X} {r : Roots X e a b} (o : p ≠ 2) (t : Aligned D r)
    (dim : finrank F (localImage D) = 2)
    (u v d : Kˣ) (i : ‖(u:K)‖ = 1) (j : ‖(v:K)‖ = 1)
    (k : ‖(v:K)-(u:K)‖ = 1)
    (m : ‖(d:K)‖ = 1 ∨ ‖(d:K)‖ = ‖(p:K)‖)
    (a' : a = d.val*u.val) (b' : b = d.val*v.val) :
    (finrank F (image (U:=ScalarH K) (localImage D)) : F) =
    1 + pairBit (value (u*v)) (value d) := by
  rcases m with m|m
  · have x : ‖a‖ = 1 := by rw [a',norm_mul,i,m,one_mul]
    have y : ‖b‖ = 1 := by rw [b',norm_mul,j,m,one_mul]
    have z : ‖b-a‖ = 1 := by rw [a',b',← mul_sub,norm_mul,k,m,one_mul]
    rw [undivided o t dim x y z,units_zero o _ _ (by rw [Units.val_mul,norm_mul,i,j,one_mul]) m,
      Nat.cast_one,add_zero]
  rw [divided_rank o t dim u v d i j m a' b',cast_bit]

def signedUnit (d : ℤ) (g : Squarefree d) : ℚˣ :=
  Units.mk0 d (Int.cast_ne_zero.mpr g.ne_zero)

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {e : ℚ} {u v w : ℚˣ}
  {B : ℕ} {d : ℤ} (g : Squarefree d)
  (r : Roots (FourSelmer.Twist.model W (1:ℚ)) e u.val v.val)

lemma fiber_elliptic (X : WeierstrassCurve ℚ) [X.IsElliptic]
    (w : CasselsRelations.Arith.Place) : (X⁄(Loc w)).IsElliptic := inferInstance

theorem at_fresh (h : Full W) (ρ : Places)
    (o : p ≠ 2) (t : Clean B u v w) (e' : w.val = v.val-u.val) (f : ¬p ∣ B) :
    (width ((r.scaled_by d g).basis (twisted h d)) ρ (fp ⟨p,hp.out⟩) : F) =
      1 + pairBit (atV (fp ⟨p,hp.out⟩) (u*v)) (atV (fp ⟨p,hp.out⟩) (signedUnit d g)) := by
  let a := fp ⟨p,hp.out⟩
  have : ((family W d)⁄K).IsElliptic := fiber_elliptic (family W d) a
  have s := ((r.scaled_by d g).basis_aligned (twisted h d)).base (ρ a)
  have b := (loc_dimension _ ρ a s).trans (odd_dim _ o)
  obtain ⟨i,j,k⟩ := t ⟨p,hp.out⟩ f
  change _ =
    1 + pairBit (value (inc K (u*v))) (value (inc K (signedUnit d g)))
  rw [map_mul]
  refine away_rank (X:=(family W d)⁄K) o s b (inc K u) (inc K v) (inc K (signedUnit d g)) i j ?_ ?_
    (map_mul _ _ _) (map_mul _ _ _)
  · change ‖algebraMap ℚ K v.val - algebraMap ℚ K u.val‖ = 1
    rw [← map_sub,← e']
    exact k
  change ‖algebraMap ℚ K (d:ℚ)‖ = 1 ∨ ‖algebraMap ℚ K (d:ℚ)‖ = ‖(p:K)‖
  rw [map_intCast]
  exact squarefree_norm g p

#print axioms at_fresh
end FourSelmer.Signed

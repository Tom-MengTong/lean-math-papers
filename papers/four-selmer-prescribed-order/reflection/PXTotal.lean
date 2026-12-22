import PXMeet
import PXAxes
import PXDiagonal

/-! An exact finite formula for the parity of the first entry in the
Smith path. Only the ranks of first-coordinate images enter the sum. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical Filter TauCeti Module
open FourSelmer.Flip FourSelmer.Twist
namespace FourSelmer.Signed
open Patch Plane
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] (D : Flat W) (ρ : Places)
  {e a b : ℚ} (r : Roots W e a b)
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

def width (v : CasselsRelations.Arith.Place) :=
  finrank F (image (U:=SC v) (localImage (chart D ρ v)))

lemma balanced (k : Aligned D r) (P : Finset Nat.Primes) :
    finrank F (locals D ρ P) = finrank F (Box P) :=
  full_rows _ (fun i => loc_dimension D ρ (spot i) (k.base _))

lemma sum_width (P : Finset Nat.Primes) : finrank F (image (U:=Box P) (locals D ρ P)) =
    width D ρ .real + ∑ p ∈ P, width D ρ (fp p) := by
  rw [locals,projected_rows,Fintype.sum_option,← Finset.sum_attach P (fun p => width D ρ (fp p))]
  rfl

lemma identity (k : Aligned D r) (P : Finset Nat.Primes)
    (c : ℚˣ) (s : (c:ℚ) = b-a) (z : Box P × Box P) (m : z ∈ locals D ρ P) :
    form P z.1 z.2 = form P z.1 (vec P c) := by
  rw [form_apply,form_apply]
  apply Finset.sum_congr rfl
  intro i _
  let v := spot i
  have u : (inc (Loc v) c).val = algebraMap ℚ (Loc v) b - algebraMap ℚ (Loc v) a :=
    (congrArg (algebraMap ℚ (Loc v)) s).trans (map_sub _ _ _)
  exact (k.base (ρ v)).quadratic (add_at v) (inc (Loc v) c) u _ (m i)

theorem parity_formula (k : Aligned D r) :
    ∀ᶠ P : Finset Nat.Primes in atTop,
      ((sizeTwo W : F) + width D ρ .real + ∑ p ∈ P, (width D ρ (fp p) : F)) =
        (P.card : F) + 1 := by
  let c := Units.mk0 (b-a) (sub_ne_zero.mpr (Ne.symm r.diff))
  filter_upwards [large D ρ,eventually_supported c,eventually_ge_atTop ({twoPrime} :
    Finset Nat.Primes)] with P hp hc ht
  obtain ⟨u,w,_⟩ := self_dual (P:=P) (ht (Finset.mem_singleton_self _))
  have v := parity (symm P) (sep P) u (balanced D ρ r k P)
    (mem_diag.mpr ⟨c,hc,rfl⟩) (identity D ρ r k P c rfl)
  rw [hp.dimension,w,sum_width] at v
  have g := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr v
  push_cast at g
  simpa only [add_assoc] using g

#print axioms parity_formula
end FourSelmer.Signed

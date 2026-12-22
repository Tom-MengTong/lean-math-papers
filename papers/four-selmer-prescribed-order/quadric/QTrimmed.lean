import QParts
import QCut
/-! The numerator sum used in each four-dimensional Fourier coefficient.
The right-hand side has no dependence on the frequency or mesh. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m : ℕ} [NeZero m] {G : Rect}
def lift (v : Vec4 m) : Pt :=
  ((↑v.1.1.val,↑v.1.2.val),(↑v.2.1.val,↑v.2.2.val))

def transform (G : Rect) (v : Vec4 m) (a : (ZMod m)ˣ) :=
  entry 1 a G (lift v) 0

theorem full_bound (h : G.Size) (v : Vec4 m) (u : ZMod m) :
    ‖Farey.complete (transform G v) u‖ ≤ 4 * (G.D:ℝ)^2 * (m:ℝ)^3 * rate m G.bad := by
  have he : Farey.complete (transform G v) u = bulk (1:ZMod m) G (lift v) u.val := by
    apply sum_congr rfl
    intro a _
    simp only [transform,entry,one_mul,Int.cast_zero,Int.cast_natCast,ZMod.natCast_zmod_val,
      zero_mul,add_zero,←mul_assoc,←AddChar.map_add_eq_mul]
    rw [add_comm]
  rw [he]
  exact all_moduli h isUnit_one _ _

theorem cut_bound (h : G.Size) (M : ℕ) (l : Farey.Den G.P) (b : Bool) (j : ℕ)
    (v : Vec4 l.val) :
    ‖Farey.trimmed M l b j (transform G v)‖ ≤
      3 * L G.P * (4 * (G.D:ℝ)^2 * (l.val:ℝ)^3 * rate l.val G.bad) :=
  Farey.trim_le M l b j _ (full_bound h v)

#print axioms cut_bound
end
end FourSelmer.Arc.Residue

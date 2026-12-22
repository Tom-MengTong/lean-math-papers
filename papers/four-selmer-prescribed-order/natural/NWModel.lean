import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A twist model valid for arbitrary Weierstrass coefficients
in characteristic zero. Complete the square before scaling. -/
open WeierstrassCurve
noncomputable section
namespace FourSelmer.Twist

variable {K : Type} [Field K] (W : WeierstrassCurve K)

def model (d : K) : WeierstrassCurve K :=
  ⟨0,d*(W.a₂+W.a₁^2/4),0,d^2*(W.a₄+W.a₁*W.a₃/2),d^3*(W.a₆+W.a₃^2/4)⟩

def change (u : Kˣ) : VariableChange K :=
  ⟨u,0,u.val*W.a₁/2,u.val^3*W.a₃/2⟩

lemma map_model {L : Type} [Field L] [CharZero L] (f : K →+* L) (d : K) :
    (model W d).map f = model (W.map f) (f d) := by
  apply WeierstrassCurve.ext <;> simp [model,map_div₀,map_ofNat]

variable [CharZero K]

theorem change_eq (u : Kˣ) :
    change W u • model W ((u:K)^2) = W := by
  apply WeierstrassCurve.ext <;>
    simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
      variableChange_a₄,variableChange_a₆,change,model,Units.val_inv_eq_inv_val] <;>
    field_simp <;> ring

theorem delta (d : K) : (model W d).Δ = d^6 * W.Δ := by
  simp only [Δ,b₂,b₄,b₆,b₈,model]
  ring

theorem elliptic [W.IsElliptic] {d : K} (p : d ≠ 0) : (model W d).IsElliptic :=
  (isElliptic_iff _).mpr (by
    rw [delta]
    exact (p.isUnit.pow 6).mul ((isElliptic_iff _).mp inferInstance))

#print axioms change_eq
#print axioms elliptic
end FourSelmer.Twist

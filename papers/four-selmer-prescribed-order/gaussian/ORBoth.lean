import NDLocal
import ORConclusion

/-! Compare the two conditional experiments on the same population.
The discrepancy here already shows up at the event j = 0. -/
open Finset Real Filter FourSelmer.Flip FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
open scoped Classical
namespace FourSelmer.GivenRank

variable {J I : Type} [Fintype I] {S : Finset J} {w : J → Row} {t : J → ℕ}
  {h m : ℕ} {A : ℝ} {a : I → ℝ} {x : I → Row}

lemma joint_zero (m : ℕ) (a : I → ℝ) (x : I → Row) (hv : ∀ i, (x i).valid) :
    joint (2*m) a x {0} = rankMass m a x := by
  rw [←mass_at_zero _ _ _ hv,joint,hist]
  refine sum_congr rfl (fun i _ => ?_)
  simp only [Set.mem_singleton_iff,(x i).order_iff (hv i)]
  by_cases z : (x i).j=0 <;> simp [z]

def difference (m : ℕ) (a : I → ℝ) (x : I → Row) :=
  rankMass m a x / joint (2*m) a x Set.univ - rankMass m a x / orderMass m a x

lemma separation {z : ℝ} (hv : ∀ i, (x i).valid) (b : Law A h m a x)
    (e : Result A h m a x z) :
    |difference m a x-rho/2| ≤ 14/h+2*cap A*scale h := by
  have l := b.elementary
  rw [joint_zero _ _ _ hv] at l
  unfold difference
  rw [show ∀ p q : ℝ, p-q-rho/2=(p-rho)-(q-rho/2) by intros;ring]
  exact (abs_sub _ _).trans (add_le_add l e.elementary)

theorem both (G : Setup A h) (L : LocalLaw A h S w t) (hx : centralOrder A h m) :
    let v := Fibers.mass S
    let y := fun i : ↥S => w i.val
    Law A h m v y ∧ |difference m v y-rho/2| ≤ 14/h+2*cap A*scale h := by
  have b := rank_condition L.proofData G hx (fun i => by unfold Fibers.mass;positivity)
    (Gaussian.normalized L.card) (fun i => L.positive _ i.property) L.tests L.tails
  exact ⟨b,separation (fun i => L.actual _ i.property) b (L.orders _ hx)⟩

#print axioms both
end FourSelmer.GivenRank

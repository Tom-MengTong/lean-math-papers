module

public import CasselsArithmetic.MixedOrientation

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D
include ev j

set_option maxHeartbeats 900000 in
theorem diagonal (σ : G) :
    test (Pnz h hg) (B σ T₀) = test (Tnz r D) (B σ P) := by
  obtain ⟨x,p⟩ := quarter T₀
  obtain ⟨y,q⟩ := quarter P
  obtain ⟨z,i⟩ := quarter (σ • P)
  have t : volume (Xcurve r D) (inc _ (up _ (B σ T₀))) z +
      volume (Xcurve r D) x (inc _ (up _ (B σ P))) = 0 := by
    simp only [sumGap,AddMonoidHom.finsetSum_apply,map_sum,← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i' _ => volume_gap h (w i') hg M (L i') σ p q i
  have sep : volume (Xcurve r D) (inc _ (up _ (B σ T₀))) z =
      volume (Xcurve r D) (inc _ (up _ (B σ T₀))) y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm) with e|e
    · apply factors
      rw [i,q,(label_stabilizer h hg σ).mpr e]
    have r' : (4:ℕ) • z = (4:ℕ) • (x+y) := by
      rw [i,swap h hg σ e,smul_add,p,q,map_add,map_add]
    rw [factors _ r',map_add,anti x,(axis_eval h hg p q _).2,lower_zero h hg w M L ev j]
    simp
  rw [sep,(axis_eval h hg p q _).1,(axis_eval h hg p q _).2] at t
  have n := token_ne h hg p q
  rcases binary (test (Pnz h hg) (B σ T₀)) with b|b <;>
    rcases binary (test (Tnz r D) (B σ P)) with c|c <;> simp [b,c,ZMod.val_one,n] at t ⊢

theorem fixed_column (σ τ : G) : σ • B τ T₀ = B τ T₀ := by
  have n := lower_zero h hg w M L ev j τ
  rcases (test_ker _ _).mp n with r|r <;> rw [r]
  · exact smul_zero _
  exact actionT _

theorem character (σ τ : G) :
    test (Pnz h hg) (B (σ*τ) T₀) = test (Pnz h hg) (B σ T₀) + test (Pnz h hg) (B τ T₀) := by
  rw [multiply,actionT,fixed_column h hg w M L ev j,map_add,add_comm]

theorem triangular : ∃ δ lam : G → F, (∀ σ τ, δ (σ*τ) = δ σ + δ τ) ∧
    (∀ σ, σ g = g → Reads σ (∏ i, Z (b i) g) (δ σ)) ∧
    (∀ σ, test (Pnz h hg) (B σ T₀) = δ σ ∧
      test (Tnz r D) (B σ T₀) = 0 ∧ test (Pnz h hg) (B σ P) = lam σ ∧
      test (Tnz r D) (B σ P) = δ σ) := by
  exact ⟨fun σ => test (Pnz h hg) (B σ T₀), fun σ => test (Pnz h hg) (B σ P),
    character h hg w M L ev j,fun _ f => (on_split h hg w M L ev f).2,
    fun σ => ⟨rfl,lower_zero h hg w M L ev j σ,rfl,(diagonal h hg w M L ev j σ).symm⟩⟩

end Mixed
end
end CasselsRelations.Arith

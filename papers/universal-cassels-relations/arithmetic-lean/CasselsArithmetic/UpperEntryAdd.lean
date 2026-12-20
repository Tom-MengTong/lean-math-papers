module

public import CasselsArithmetic.UpperEntryColumn

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace UpperEntry
open Mixed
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


def κ (σ : G) := test (Pnz h hg) (B σ P) + test (Pnz h hg) (B σ T₀)

theorem additive {σ ρ : G} (e : σ g = g) (f : ρ g = g) :
    κ h hg w M L (σ*ρ) = κ h hg w M L σ + κ h hg w M L ρ := by
  unfold κ
  rw [multiply,multiply,fixed_actions h hg σ e,fixed_actions h hg σ e,
    fixed_actions h hg ρ f,fixed_actions h hg ρ f,map_add,map_add]
  abel

include ev j in
theorem conjugate {τ σ ρ : G} (k : τ g = -g) (e : σ g = g) (f : ρ g = g)
    (y : σ*τ = τ*ρ) : κ h hg w M L σ = κ h hg w M L ρ := by
  have a := congrArg (fun z => test (Pnz h hg) (B z P)) y
  rw [multiply,multiply,fixed_actions h hg σ e,swap h hg τ k,
    fixed_actions h hg ρ f,map_add,map_add,map_add,map_add] at a
  have c := first_test h hg (B ρ P) τ k
  rw [map_add,← Mixed.diagonal h hg w M L ev j] at c
  unfold κ
  rw [← c,add_comm _ (test (Pnz h hg) (B ρ P)),← add_assoc]
  rw [show ∀ v : F, v+v=0 by decide,zero_add]
  apply add_left_cancel (a := test (Pnz h hg) (B τ P))
  rw [add_comm (test _ (B σ P)),a,add_comm]

include ev in
theorem restricted {σ : G} (e : σ g = g) (f : σ (R D g) = R D g) :
    Mixed.Reads σ (∏ i, ((b i).W:Closure)) (κ h hg w M L σ) := by
  have m : Mixed.Reads σ (∏ i, Z (b i) g * ((b i).W:Closure))
      (test (Pnz h hg) (B σ P)) := by
    simp only [sumGap,AddMonoidHom.finsetSum_apply,map_sum]
    exact remove_ref (fun i => compare h (w i) hg M (L i) e f) ev
      (mul_ne_zero (Zne h hg) (by exact_mod_cast Int.natAbs_ne_zero.mp h.w))
      (by simp [Z,e])
  have n := m.mul (on_split h hg w M L ev e).2
  rw [Finset.prod_mul_distrib,mul_comm (∏ i, Z (b i) g) _,mul_assoc,← sq] at n
  exact n.unwrap (by simp [Z,e]) (Finset.prod_ne_zero_iff.mpr fun i _ => Zne (w i) hg)

end UpperEntry
end
end CasselsRelations.Arith

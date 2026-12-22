import FNFinite
import ITMarked

/-! Valuation parities of the first Kummer coordinate define characters
of the actual two-Selmer group, including the torsion directions. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip
noncomputable section
open scoped Classical
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick
variable {τ : QFinPlaces} {σ : QRealPlace} {d P M a b c : ℚ}
  [(Family.curve d P M).IsElliptic] {x : Two (Family.curve d P M) τ σ}

lemma parity_square {p : ℕ} [Fact p.Prime] {t r u : ℚ} (ht : t ≠ 0)
    (hr : r ≠ 0) (e : r = t*u^2) :
    (padicValRat p r : F) = (padicValRat p t : F) := by
  have hu : u ≠ 0 := by rintro rfl; simp at e; contradiction
  rw [e,padicValRat.mul ht (pow_ne_zero 2 hu),padicValRat.pow,Int.cast_add,Int.cast_mul]
  norm_num; exact Or.inl (by decide)

lemma triple_for (x : Two (Family.curve d P M) τ σ) :
    ∃ a b c : ℚ, Represents x (2*d*P) (2*d*M) a b c :=
  Family.triple_exists (Family.curve d P M).toAffine (2*d*P) (2*d*M) (explicit₂ (Family.curve d P M) τ σ (Multiplicative.ofAdd x))

def vbit (p : ℕ) (x : Two (Family.curve d P M) τ σ) : F :=
  ↑(padicValRat p (triple_for x).choose)

lemma Represents.vbit_eq (e : Represents x (2*d*P) (2*d*M) a b c) (p : ℕ) [Fact p.Prime] :
    vbit p x = (padicValRat p a : F) := by
  obtain ⟨b',c',f⟩ := (triple_for x).choose_spec
  obtain ⟨h0,h1,h2⟩ := Family.roots d P M
  obtain ⟨u,_,_,hu,_⟩ := Family.Writes.squares e f h0 h1 h2
  exact parity_square (Family.Writes.first e h0) (Family.Writes.first f h0) hu

lemma vbit_add (p : ℕ) [Fact p.Prime]
    (x y : Two (Family.curve d P M) τ σ) :
    vbit p (x+y) = vbit p x + vbit p y := by
  obtain ⟨a,b,c,e⟩ := triple_for x
  obtain ⟨u,v,w,f⟩ := triple_for y
  have h0 := (Family.roots d P M).1
  rw [(e.plus f).vbit_eq,e.vbit_eq,f.vbit_eq,
    padicValRat.mul (Family.Writes.first e h0) (Family.Writes.first f h0),Int.cast_add]

def vchar (p : ℕ) [Fact p.Prime] :
    Two (Family.curve d P M) τ σ →ₗ[F] F :=
  AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (vbit p) (vbit_add p))

#print axioms Represents.vbit_eq
#print axioms vchar
end FourSelmer.Pick

import NHPlaces
import FNSample

/-! Identify the whole data row, including the group structures, not
just its order or the dimensions of its elementary quotients. -/
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
open TauCeti WeierstrassCurve TauCeti.ContCohomology
open FourSelmer.Sample FourSelmer.Pick
namespace FourSelmer.Completions
variable (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace)
local notation "s" => (fun _ : Unit => σ)

/-- Package subgroups by their inclusions, hence compatibly with equality. -/
private def package {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (U : AddSubgroup A) (V : AddSubgroup B) (Z : AddSubgroup C)
    (f : ∀ x : V, (4:ℕ) • x = 0) (r : ℕ) : Row :=
  { S₂ := U, S₄ := V, Sha := Z, exponent := f, rank := r }

private theorem package_eq {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {U U' : AddSubgroup A} {V V' : AddSubgroup B} {Z Z' : AddSubgroup C}
    (u : U=U') (v : V=V') (z : Z=Z') (f : ∀ x : V, (4:ℕ) • x = 0)
    (g : ∀ x : V', (4:ℕ) • x = 0) (r : ℕ) :
    package U V Z f r = package U' V' Z' g r := by
  subst U' V' Z'
  rfl

theorem row [W.IsElliptic] :
    Tier.sampleRow W τ s = Tower.asRow W :=
  package_eq (selmer W τ σ 2) (selmer W τ σ 4) (Completions.sha W τ σ)
    (Tier.exponent_four W τ s) (Tower.exponent W 4) (Module.finrank ℤ W.toAffine.Point)

open scoped Classical

def canonical (ν : Bool) (l k : ℤ) (p d : ℕ) : Row :=
  if _ : (Pick.model ν l k p d).IsElliptic then Tower.asRow (Pick.model ν l k p d)
  else { S₂ := Unit, S₄ := ZMod 1, Sha := ZMod 1, exponent := fun _ => Subsingleton.elim _ _, rank := 0 }

theorem identify (ν : Bool) (l k : ℤ) :
    realRow (rational τ σ) ν l k = canonical ν l k := by
  funext p d
  by_cases h : (Pick.model ν l k p d).IsElliptic
  · simp only [realRow,canonical,dite_eq_left h]
    exact row (Pick.model ν l k p d) τ σ
  simp only [realRow,canonical,dite_eq_right h]

variable {ν : Bool} {l k : ℤ} {p d : ℕ}

theorem regular (z : GroupStatement (canonical ν l k p d)) :
    (Pick.model ν l k p d).IsElliptic := by
  by_contra h
  obtain ⟨r,j,_,m,_⟩ := z.2.2
  simp only [canonical,dite_eq_right h] at m
  change Nat.card Unit = 2^(r+2) at m
  rw [Nat.card_eq_fintype_card,Fintype.card_unit] at m
  exact (Nat.one_lt_two_pow (by omega : r+2≠0)).ne m

theorem on_curve (v : (Pick.model ν l k p d).IsElliptic) :
    letI := v
    canonical ν l k p d = Tower.asRow (Pick.model ν l k p d) := by
  simp only [canonical,dite_eq_left v]

#print axioms row
#print axioms identify
#print axioms regular
end FourSelmer.Completions

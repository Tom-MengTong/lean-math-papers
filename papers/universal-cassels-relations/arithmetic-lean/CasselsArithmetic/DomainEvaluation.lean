module

public import CasselsArithmetic.DomainKernel
public import CasselsArithmetic.FlexibleRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Domain
open Primes CasselsRelations.Frame Blocks42 Atlas Coordinate GlobalTag
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable (t : Data o b D g τ) (s : Split D q l)
local notation "X" => Xcurve (b t.ref) D
local notation "Y" => model (coeffA (b t.ref) D) (coeffB (b t.ref) D)
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b
local notation "G" => t.good t.ref
local notation "ε" => eps ∘ q

open Statement
open FixedTwist
local notation "N" => Trace.levels o b Trace.M
local notation "W" => Trace.levels o b Trace.W
local notation "H₀" => Trace.levels o b Trace.orient
local notation "R₁" => vec o q
local notation "R₂" => barVec o q

variable {n : ℕ}
set_option Elab.async false

/-- The pure class of a signed lift. -/
def inclusion (A : Vec n →+ S) : Vec n →ₗ[F] V t :=
  ((forget t).symm.toAddMonoidHom.comp ((Atlas.project t).comp A)).toZModLinearMap 2

variable (A : Vec n →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2) (k : Vec n →ₗ[F] (J → F))

include s in
theorem left (w : OnK (q := q) t k.toAddMonoidHom A) (u : U)
    (e : Trace.total I u = 0) (x y : Vec n) :
    Φ t u (inclusion t A x) (inclusion t A y) =
      ∑ i, N u i * FixedTwist.pair (R₂ i) (R₂ i) (k x) (k y) := by
  change Atlas.phi t u (Atlas.project t (A x)) (Atlas.project t (A y)) = _
  rw [pull]
  exact Atlas.kk t s _ A w x y u e

theorem mixed (w : OnK (q := q) t k.toAddMonoidHom A) (u : U)
    (e : u ∈ (F₀).J) (x : Vec n) (y : V t) :
    Φ t u (inclusion t A x) y =
      ∑ i, H₀ u i * FixedTwist.pair (R₂ i) (R₁ i) (k x) (primary t s y) := by
  let _ : (X).IsElliptic := (G).elliptic.2
  obtain ⟨z,ez,yz⟩ := alpha_spec t s (forget t y)
  let M := Flexible.graph s (b t.ref) τ
  let f : M →+ (J → F) := (AddMonoidHom.snd _ _).comp M.subtype
  let B : M →+ S := (AddMonoidHom.fst _ _).comp M.subtype
  have p : OnH (q := q) t f B := ⟨fun h => h.property.1,fun h => h.property.2⟩
  change Atlas.phi t u (Atlas.project t (A x)) (forget t y) = _
  rw [← ez,pull]
  exact Atlas.kh t s _ A f B w p x ⟨(z,_),yz⟩ u e

theorem quotient (u : U) (e : u ∈ (F₀).J₀) (x y : V t) :
    Φ t u x y = ∑ i, W u i * FixedTwist.pair (R₁ i) (R₁ i) (primary t s x) (primary t s y) := by
  obtain ⟨v,hv,lv⟩ := alpha_spec t s (forget t x)
  obtain ⟨w,hw,lw⟩ := alpha_spec t s (forget t y)
  rw [Statement.apply,← hv,← hw]
  exact Flexible.read t s v w _ _ u e lv lw

end Domain
end
end CasselsRelations.Arith

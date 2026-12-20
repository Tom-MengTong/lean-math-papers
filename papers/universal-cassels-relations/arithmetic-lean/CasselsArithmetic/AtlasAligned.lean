module

public import CasselsArithmetic.AtlasThree
public import CasselsArithmetic.AtlasSections
public import CasselsArithmetic.AtlasTable

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Atlas
open Primes CasselsRelations.Frame Blocks42
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
    {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
    {g : Closure} {τ : Places}
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable (t : Data o b D g τ)
local notation "X" => Xcurve (b t.ref) D
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ 2
local notation "U" => I → F
local notation "F₀" => Trace.flag o b

variable {n r : ℕ} {L : Tail n P} {f : Site n P → ℕ}
    [(Xcurve (b t.ref) D).IsElliptic]
    [(model (coeffA (b t.ref) D) (coeffB (b t.ref) D)).IsElliptic]
    (z : Chart (b t.ref) D τ L f (t.good t.ref))
    {a : Vec r →ₗ[F] Vec n}
    {y : Vec r →+ WeierstrassCurve.selmerGroup (Xcurve (b t.ref) D) (L := Loc) τ z.ψ.dual.degree}

local notation "R" => Trace.rows o b t.ref
local notation "A" => baseK z
local notation "B" => baseH z y
variable (al : Aligned o L f D)

include al
omit [Fintype I] in
theorem on_left : OnK (q := f) t (colK L) A :=
  ⟨baseK_tag z,colK_pass al⟩

omit [Fintype I] in
theorem on_right (e : z.Above a y) : OnH (q := f) t (colH L a) B :=
  ⟨baseH_tag z e,colH_pass al⟩

theorem on_top (y : Vec r →+ (Xcurve (b t.ref) D).selmerGroup (L := Loc) τ z.ψ.dual.degree)
    (u : LinearMap.ker (Trace.rows o b t.ref).parity) :
    (table t A (baseH z y) u.val).1 = ∑ p, (R).m u p • primeKK o L f p := by
  obtain ⟨l,s⟩ := split_aligned al
  funext ⟨j,i⟩
  rw [top,kk t s _ _ (on_left t z al) _ _ _ u.property]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem on_cross (e : z.Above a y) (u : (F₀).J) :
    (table t A B u.val).2.1 = ∑ p, (R).h u p • primeKH o L f a p := by
  obtain ⟨l,s⟩ := split_aligned al
  funext ⟨i,j⟩
  rw [across,kh t s _ _ _ _ (on_left t z al) (on_right t z al e) _ _ _ u.property]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem on_bottom (e : z.Above a y) (u : (F₀).J₀) :
    (table t A B u.val).2.2 = ∑ p, (R).w u p • primeHH o L f a p := by
  obtain ⟨l,s⟩ := split_aligned al
  funext ⟨j,i⟩
  rw [bottom,hh t s _ _ (on_right t z al e) _ _ _ u.property]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end Atlas
end
end CasselsRelations.Arith

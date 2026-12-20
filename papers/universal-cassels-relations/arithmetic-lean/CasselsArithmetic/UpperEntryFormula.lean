module

public import CasselsArithmetic.UpperEntryAdd
public import CasselsArithmetic.UpperEntryExtend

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


include ev j in
theorem formula {σ : G} (e : σ g = g) :
    Mixed.Reads σ (∏ i, ((b i).W:Closure)) (κ h hg w M L σ) := by
  obtain ⟨z,f⟩ := IsAlgClosed.exists_pow_nat_eq (∏ i, ((b i).W:Closure)) (by decide : 0 < 2)
  exact ⟨z,f,extend hg h.d (κ h hg w M L) z (by intro τ; simp [f])
    (fun _ _ s t => additive h hg w M L s t)
    (fun _ _ _ u s t p => conjugate h hg w M L ev j u s t p)
    (fun _ s t => (restricted h hg w M L ev s t).root f) σ e⟩

include ev j in
theorem upper {σ : G} (e : σ g = g)
    (q : test (Pnz h hg) (B σ T₀) = 0) :
    Mixed.Reads σ (∏ i, ((b i).W:Closure)) (test (Pnz h hg) (B σ P)) := by
  simpa only [κ,q,add_zero] using formula h hg w M L ev j e

end UpperEntry
end
end CasselsRelations.Arith

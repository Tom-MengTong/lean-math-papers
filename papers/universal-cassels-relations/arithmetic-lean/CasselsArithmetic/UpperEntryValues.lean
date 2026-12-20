module

public import CasselsArithmetic.UpperEntryMask
public import CasselsArithmetic.UpperEntryMinus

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


variable {J : Type} [Fintype J] {o : Old J}
  (c : ∀ i, Certified (b i) o.d) (u : ∀ i, covered o (b i))
  {σ : G} {v : J → F} {e : F}
  (l : ∀ i, Mixed.Reads σ (o.p i) (v i)) (m : Mixed.Reads σ (-1) e)
open Trace

include ev c u l m

theorem lower_read (p : σ g = g) :
    test (Tnz r D) (B σ T₀) =
      negative (∏ i, (b i).N)*e + ∑ i, (∑ j, Trace.M (o.p i) (b j))*v i := by
  have n (i : I) := Int.natAbs_ne_zero.mp (c i).n_ne
  exact (on_split h hg w M L ev p).1.unique
    (row_read Row.N n (fun i q pr d =>
      exists_old o pr ((c i).atN q pr d).1 (u i q pr (Or.inr d))) l m)
    (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast n i)

include j in
theorem upper_read (p : σ g = g) :
    test (Pnz h hg) (B σ P) + test (Pnz h hg) (B σ T₀) =
      negative (∏ i, (b i).W)*e + ∑ i, (∑ j, Trace.W (o.p i) (b j))*v i := by
  have n (i : I) := Int.natAbs_ne_zero.mp (c i).w_ne
  exact (formula h hg w M L ev j p).unique
    (row_read Row.W n (fun i q pr d =>
      exists_old o pr ((c i).atW q pr d).1 (u i q pr (Or.inl d))) l m)
    (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast n i)

end UpperEntry
end
end CasselsRelations.Arith

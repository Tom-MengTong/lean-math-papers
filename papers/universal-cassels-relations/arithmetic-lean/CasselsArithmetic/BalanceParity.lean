module

public import CasselsArithmetic.BalanceOrder
public import CasselsArithmetic.BalanceSize
public import CasselsArithmetic.ReadSurjection
public import CasselsArithmetic.AlternatingTate
public import CasselsArithmetic.FlexibleIndex
public import CasselsArithmetic.AtlasPure

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Balance
open Primes CasselsRelations.Frame
variable {P J : Type} [Fintype P] [Fintype J] {o : Old P}
    {D : ℕ} {q l : J → ℕ} {r : Row}
    (h : Good r D) (c : Certified r o.d) (a : Admissible o D)
    (v : covered o r) (s : Atlas.Split D q l)
local notation "Y" => model (coeffA r D) (coeffB r D)
local notation "X" => model (-2*coeffA r D) (coeffT r D)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 120000

include c a v s in
/-- The alternating obstruction on the second isogeny group has
trivial radical for every admissible D, including the empty set of
split twist primes. This is a statement about the finite defect. -/
theorem perfect (τ : Places) [(Y).IsElliptic] [(Xcurve r D).IsElliptic]
    (ψ : Isogeny (Xcurve r D).toAffine (Y).toAffine) (d : ψ.degree = 2) :
    Function.Injective (shaForm ψ τ d (real_full h ψ d)) := by
  have z : ReadCover o D q := by
    refine ⟨a,s.all,⟨l,s.sp⟩,?_⟩
    intro r e i
    let _ : Fact (q i).Prime := ⟨s.sp.pr i⟩
    exact avoid_admissible a e (s.sp.dv i)
  apply (shaForm_injective_iff ψ τ d (real_full h ψ d)).mpr
  apply exact_of_reads ψ τ d (real_full h ψ d)
  apply reads_onto ψ τ d h c z v
  intro w test
  exact (Flexible.local_iff h c a v s w 0).1.mpr ⟨rfl,test⟩

include c a v s in
theorem even_order (τ : Places) :
    let _ : (Xcurve r D).IsElliptic := h.elliptic.2
    ∃ k : ℕ, Nat.card (Ordinary (W := Xcurve r D) τ
      (T := rationalT r D) h.only_two.2 2 rfl) = 2^(2*k) := by
  dsimp only
  let _ : (Y).IsElliptic := h.elliptic.1
  let _ : (Xcurve r D).IsElliptic := h.elliptic.2
  obtain ⟨ψ,d,n,z⟩ := square_order h c a v s τ
  have : Finite (ShaDefect ψ τ d) := Nat.finite_of_card_ne_zero (by
    intro e
    rw [e,mul_zero] at z
    exact (by positivity : 0 < (2:ℕ)^(2*n)).ne z)
  have reg : regular (A := ShaDefect ψ τ d) (shaForm ψ τ d (real_full h ψ d)) := by
    intro x hx
    apply perfect h c a v s τ ψ d
    rw [map_zero]
    exact AddMonoidHom.ext hx
  obtain ⟨m,g⟩ := alternating_card (A := ShaDefect ψ τ d) _ (h.sha_alternating ψ τ d) reg
  exact cancel _ _ n m z g

/-- Parity for the actual pure two-Selmer group on the full progression. -/
theorem parity {I : Type} [Fintype I] {b : I → Row} {g : Closure} {τ : Places}
    (t : Atlas.Data o b D g τ) : ∃ k : ℕ, Nat.card (Atlas.Pure t) = 2^(2*k) := by
  obtain ⟨l,s⟩ := Flexible.indexing t.adm
  exact even_order (t.good t.ref) (t.cert t.ref) t.adm (t.cv t.ref) s τ

theorem even_of_size {I : Type} [Fintype I] {b : I → Row} {g : Closure} {τ : Places}
    (t : Atlas.Data o b D g τ) {m : ℕ} (e : Nat.card (Atlas.Pure t) = 2^m) : Even m := by
  obtain ⟨n,f⟩ := parity t
  have z : m = 2 * n := Nat.pow_right_injective (by decide : 1 < (2:ℕ)) (e.symm.trans f)
  exact ⟨n,z.trans (two_mul _)⟩

end Balance
end
end CasselsRelations.Arith

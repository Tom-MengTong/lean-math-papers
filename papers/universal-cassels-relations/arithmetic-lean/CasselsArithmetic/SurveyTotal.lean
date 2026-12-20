module

public import CasselsArithmetic.SurveySupport

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Survey
open Primes CasselsRelations.Frame Delta
variable {I J P : Type} [Fintype I] [Fintype J] [Fintype P]
  {r : Row} {b : I → Row} {D : ℕ} {o : Old P} {q l : J → ℕ}
  {g : Closure} [(Xcurve r D).IsElliptic] [∀ i, (Xcurve (b i) D).IsElliptic]
  {h : Good r D} {w : ∀ i, Good (b i) D} {hg : g^2 = 5} {τ : Places}
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "S" => WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2
local notation "Z" => Z1 (AbsoluteGaloisGroup ℚ) U
local notation "into" => ZMod.toRatAddCircle 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
variable (u : Setup r b D o q l)
    {x y : WeierstrassCurve.selmerGroup (Xcurve r D) (L := Loc) τ 2}
    (t : Table h hg w τ x y)
local notation "xs" => fun v => Delta.localRep (τ v) t.ξ
local notation "ys" => fun v => Delta.localRep (τ v) t.ζ
local notation "cs" => fun v i => t.c i v
local notation "ref₈" => eight h h hg
local notation "rows₈" => fun i => eight h (w i) hg

open Finset
local notation "sumAt" => fun p => ∑ i, MS.finiteInv (t.c i) p

theorem Table.expand :
    (∑ i, total (t.c i)) = infinity (∑ i, t.c i .real) + ∑ᶠ p, sumAt p := by
  simp only [total,Finset.sum_add_distrib,map_sum]
  exact congrArg (_ + ·) (sum_finsum_comm univ (fun i => MS.finiteInv (t.c i)) (fun i _ => t.finite i))

include u
/-- No class number or density estimate enters the finite sum. The local
identities determine its entire support, even when the prime lists are empty. -/
theorem Table.add_up {moving : J → F} {outer : ℕ → F} {coeff : ℕ → F}
    (rv : ∑ i, t.c i .real = 0) (dy : ∑ i, t.c i (finitePlace 2) = 0)
    (fv : ∑ i, t.c i (finitePlace 5) = 0)
    (inert : ∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → ¬IsSquare (5:ZMod p) →
      ∑ i, t.c i (finitePlace p) = 0)
    (new : ∀ j, sumAt ⟨q j,u.sp.pr j⟩ = into (moving j))
    (old : ∀ p : ℕ, ∀ [f : Fact p.Prime], 2 < p → p ≠ 5 → ¬p ∣ D →
      sumAt ⟨p,f.out⟩ = into (coeff p * outer p))
    (supp : ∀ p : ℕ, ∀ [Fact p.Prime], 2 < p → p ≠ 5 → (∀ i, o.p i ≠ p) → coeff p = 0) :
    (∑ i, total (t.c i)) = into ((∑ j, moving j) + ∑ i, coeff (o.p i) * outer (o.p i)) := by
  let f : J ⊕ P → Nat.Primes := Sum.elim (fun j => ⟨q j,u.sp.pr j⟩)
    (fun i => ⟨o.p i,Trace.pr o i⟩)
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (u.sp.inj (congrArg Subtype.val e))
    · exact (u.coprime b a (congrArg Subtype.val e.symm)).elim
    · exact (u.coprime a b (congrArg Subtype.val e)).elim
    exact congrArg Sum.inr (o.sys.inj (mem_univ _) (mem_univ _) (congrArg Subtype.val e))
  have subset : Function.support sumAt ⊆ ↑(univ.image f) := by
    rintro ⟨p,hp⟩ hp'
    let _ : Fact p.Prime := ⟨hp⟩
    by_cases d : p = 2
    · subst p
      exact (hp' ((t.finite_value 2).trans (by erw [dy,map_zero]))).elim
    by_cases np : p = 5
    · subst p
      exact (hp' ((t.finite_value 5).trans (by erw [fv,map_zero]))).elim
    have odd : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm d)
    by_cases dv : p ∣ D
    · by_cases sp : IsSquare (5:ZMod p)
      · obtain ⟨j,e⟩ := (u.all _ hp).mp ⟨dv,nb_zero.mpr (by simpa using sp)⟩
        exact mem_image.mpr ⟨Sum.inl j,mem_univ _,Subtype.ext e⟩
      exact (hp' ((t.finite_value p).trans (by erw [inert p odd sp,map_zero]))).elim
    by_cases ex : ∃ i, o.p i = p
    · obtain ⟨i,e⟩ := ex
      exact mem_image.mpr ⟨Sum.inr i,mem_univ _,Subtype.ext e⟩
    exact (hp' ((old p odd np dv).trans (by rw [supp p odd np (not_exists.mp ex),zero_mul,map_zero]))).elim
  rw [t.expand,rv,map_zero,zero_add,finsum_eq_sum_of_support_subset _ subset,
    sum_image inj.injOn,Fintype.sum_sum_type,map_add,map_sum,map_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun j _ => new j)) (sum_congr rfl ?_)
  intro i _
  let _ : Fact (o.p i).Prime := ⟨Trace.pr o i⟩
  exact old _ (o.sys.odd i (mem_univ _)) (Trace.not_five o i) (u.out i)

end Survey
end
end CasselsRelations.Arith

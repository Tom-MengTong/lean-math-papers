module

public import CasselsArithmetic.TraceSeparate

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Trace
open Primes CasselsRelations.Frame
variable {I J : Type} [Fintype I] [Fintype J] {o : Old I} {b : J → Row}

abbrev Pick (u : J → F) := {i : J // u i ≠ 0}
def active (b : J → Row) (u : J → F) (j : Pick u) : Row := b j.val

theorem sum_active {M : Type} [AddCommMonoid M] [Module F M] (u : J → F) (v : J → M) :
    (∑ i, u i • v i) = ∑ i : Pick u, v i.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => u i ≠ 0) (fun i => u i • v i)]
  have e : (∑ j : {i : J // ¬ u i ≠ 0}, u j.val • v j.val) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [not_not.mp j.property,zero_smul]
  rw [e,add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [(binary _).resolve_left j.property,one_smul]

def total (J : Type) [Fintype J] : (J → F) →ₗ[F] F :=
  ∑ i, LinearMap.proj i

theorem total_eq (u : J → F) : total J u = ∑ i, u i := by
  simp [total,LinearMap.sum_apply]

theorem total_zero (u : J → F) : total J u = 0 ↔ Even (Fintype.card (Pick u)) := by
  have f := sum_active u (fun _ => (1:F))
  simp only [smul_eq_mul,mul_one,Finset.sum_const,Finset.card_univ,nsmul_one] at f
  rw [total_eq,f,← ZMod.val_eq_zero, ZMod.val_natCast,Nat.even_iff]

def levels (o : Old I) (b : J → Row) (f : ℕ → Row → F) : (J → F) →ₗ[F] (I → F) :=
  LinearMap.pi fun i => ∑ j, f (o.p i) (b j) • (LinearMap.proj j : (J → F) →ₗ[F] F)

def M (p : ℕ) (r : Row) := parity p r.N
def W (p : ℕ) (r : Row) := parity p r.W

theorem levels_at (o : Old I) (b : J → Row) (f : ℕ → Row → F) (u : J → F) (i : I) :
    levels o b f u i = ∑ j : Pick u, f (o.p i) (b j.val) := by
  rw [← sum_active u (fun j => f (o.p i) (b j))]
  simp [levels,LinearMap.sum_apply,smul_eq_mul,mul_comm]

open LinearMap

def flag (o : Old I) (b : J → Row) : Flag (J → F) where
  J := ker (total J) ⊓ ker (levels o b M)
  J₀ := ker (total J) ⊓ ker (levels o b M) ⊓ ker (levels o b orient)
  J₁ := ker (total J) ⊓ ker (levels o b M) ⊓ ker (levels o b orient) ⊓ ker (levels o b W)
  first := inf_le_left
  second := inf_le_left

def rows (o : Old I) (b : J → Row) (j : J) : Rows (flag o b) I where
  parity := total J
  ref := Pi.single j 1
  odd := by simp [total_eq,Pi.single_apply]
  m := (levels o b M).domRestrict _
  h := (levels o b orient).domRestrict _
  w := (levels o b W).domRestrict _
  mker u := ⟨fun e => ⟨u.property,e⟩, fun e => e.2⟩
  hker u := ⟨fun e => ⟨u.property,e⟩, fun e => e.2⟩
  wker u := ⟨fun e => ⟨u.property,e⟩, fun e => e.2⟩

end Trace
end
end CasselsRelations.Arith

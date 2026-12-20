module

public import CasselsArithmetic.ErrorSupport
public import CasselsArithmetic.TateReciprocity

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

open QuotientAddGroup Filter

abbrev fp (p : Nat.Primes) := Place.finite p.val p.property

theorem fp_inj : Function.Injective fp := by
  intro p q e
  exact Subtype.ext (Place.finite.inj e)

section
variable {M : Place → Type} [∀ v, AddCommGroup (M v)]

def injectSlot (M : Place → Type) [∀ v, AddCommGroup (M v)] (p : Nat.Primes) :
    M (fp p) →+ ∀ v, M v :=
  AddMonoidHom.mk' (fun a => Pi.single (fp p) a) (by
    intro a b
    funext v
    rw [Pi.add_apply]
    by_cases e : v = fp p
    · subst v; simp
    · simp [Pi.single_eq_of_ne e])

/-- Only the restriction to finite-error tuples is determined by the
individual slots. No continuity on the unrestricted product is used. -/
theorem character_slots (χ : (∀ v, M v) →+ ZMod 2) (b : ∀ v, M v)
    (r : b .real = 0) (k : ∀ᶠ p : Nat.Primes in cofinite, b (fp p) = 0) :
    χ b = ∑ᶠ p, χ (injectSlot M p (b (fp p))) := by
  let F := (eventually_cofinite.mp k).toFinset
  have off : ∀ p ∉ F, b (fp p) = 0 := by
    intro p hp
    by_contra e
    exact hp (((eventually_cofinite.mp k).mem_toFinset).mpr e)
  have decomp : (∑ p ∈ F, injectSlot M p (b (fp p))) = b := by
    funext v
    rw [Finset.sum_apply]
    cases v with
    | real =>
      rw [r]
      exact Finset.sum_eq_zero fun p _ => Pi.single_eq_of_ne (by simp [fp]) _
    | finite n hn =>
      let i : Nat.Primes := ⟨n,hn⟩
      change (∑ p ∈ F, injectSlot M p (b (fp p)) (fp i)) = b (fp i)
      rw [Finset.sum_eq_single i]
      · exact Pi.single_eq_same _ _
      · exact fun p _ h => Pi.single_eq_of_ne (fun e => h (fp_inj e.symm)) _
      · intro h; rw [off i h,map_zero]; rfl
  rw [finsum_eq_sum_of_support_subset _ (s := F) (by
    intro p hp
    by_contra e
    exact hp (by dsimp only; rw [off p e,map_zero,map_zero])),← map_sum,decomp]

theorem outside_diagonal {A : Type} [AddCommGroup A] (D : A →+ ∀ v, M v)
    (two : ∀ v (x : M v), (2:ℕ) • x = 0) (b : ∀ v, M v) (hb : b ∉ D.range) :
    ∃ χ : (∀ v, M v) →+ ZMod 2, (∀ a, χ (D a) = 0) ∧ χ b ≠ 0 := by
  let m := mk' D.range
  have kill : ∀ x : (∀ v, M v) ⧸ D.range, (2:ℕ) • x = 0 := by
    intro x
    obtain ⟨c,rfl⟩ := mk'_surjective D.range x
    rw [← map_nsmul, show (2:ℕ) • c = 0 from funext fun v => two v (c v), map_zero]
  have bad : ¬ ∀ χ, evalDefect m b χ = 0 :=
    mt (binary_separate m kill b).mp (mt (eq_zero_iff b).mp hb)
  obtain ⟨χ,hχ⟩ := not_forall.mp bad
  exact ⟨χ.comp m,fun a => (congrArg χ ((eq_zero_iff _).mpr ⟨a,rfl⟩)).trans (map_zero _),hχ⟩
end
end
end CasselsRelations.Arith

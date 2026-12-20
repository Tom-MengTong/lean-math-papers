module

public import CasselsArithmetic.TwoTests

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology
open Isogeny.Hom (ofIsogeny)

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]

variable (two : ∀ x : M, x+x = 0)
omit [TopologicalSpace G] in
include two in
theorem four_boundary (card : Nat.card M = 4) {σ : G} {x : M} (h : σ • x ≠ x)
    {y : M} (fix : σ • y = y) : ∃ z : M, σ • z - z = y := by
  by_cases ny : y = 0
  · exact ⟨0,by simp [ny]⟩
  have nx : x ≠ 0 := fun e => h (by rw [e,smul_zero])
  have nz : σ • x ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr nx
  have ne : x ≠ y := fun e => h (by rw [e,fix])
  have t : σ • x ≠ y := fun e => ne (MulAction.injective σ (e.trans fix.symm))
  let s : Finset M := {0,x,σ • x,y}
  have size : s.card = 4 := by
    unfold s
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm nx,Ne.symm nz,Ne.symm ny]),
        Finset.card_insert_of_notMem (by simp [Ne.symm h,ne]),
        Finset.card_insert_of_notMem (by simpa using t),Finset.card_singleton]
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite M
  have all : s = Finset.univ := Finset.eq_univ_of_card s (size.trans (card.symm.trans
    (Nat.card_eq_fintype_card (α := M))))
  have l : σ • x - x ∈ s := by rw [all];simp
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with z|z|z|z
  · exact (h (sub_eq_zero.mp z)).elim
  · exact ⟨x,by
      have nx' : σ • x = x+x := sub_eq_iff_eq_add.mp z
      exact (False.elim (nz (nx'.trans (two x))))⟩
  · exact (nx (by simpa using z)).elim
  exact ⟨x,z⟩

omit [TopologicalSpace G] in
include two in
theorem four_fixed (card : Nat.card M = 4) (σ : G) (x y : M) (n : x ≠ 0) (m : y ≠ 0)
    (u : x ≠ y) (p : σ • x = x) (q : σ • y = y) (z : M) : σ • z = z := by
  let s : Finset M := {0,x,y,x-y}
  have size : s.card = 4 := by
    have a : x-y ≠ 0 := sub_ne_zero.mpr u
    have b : x ≠ x-y := by intro e; apply m; exact (sub_eq_self.mp e.symm)
    have c : y ≠ x-y := by intro e;apply n;rw [sub_eq_iff_eq_add.mp e.symm];exact two _
    unfold s
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm n,Ne.symm m,Ne.symm a]),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or];exact ⟨u,b⟩),
        Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using c),Finset.card_singleton]
  have : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite M
  have all : s = Finset.univ := Finset.eq_univ_of_card s
    (size.trans (card.symm.trans Nat.card_eq_fintype_card))
  have l : z ∈ s := by rw [all];simp
  simp only [s,Finset.mem_insert,Finset.mem_singleton] at l
  rcases l with rfl|rfl|rfl|rfl
  · exact smul_zero _
  · exact p
  · exact q
  rw [smul_sub,p,q]

variable [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul G M]

include two in
theorem index_two_inj (H : Subgroup G)
    (outside : ∀ a b : G, a ∉ H → b ∉ H → a*b ∈ H)
    (step : ∀ a : G, a ∉ H → ∀ y : M, a • y = y → ∃ z : M, a • z - z = y)
    (fixed : ∀ a ∈ H, ∀ x : M, a • x = x)
    (c : H1 G M) (h : explicitRes1 G M H c = 0) : c = 0 := by
  induction c using QuotientAddGroup.induction_on with
  | _ z =>
    rw [explicitRes1_mk,H1pi_eq_zero_iff] at h
    obtain ⟨m,hm⟩ := mem_B1_iff.mp h
    have zero (a : G) (u : a ∈ H) : z.val a = 0 := by
      have j := hm ⟨a,u⟩
      change a • m - m = _ at j
      rw [fixed a u,sub_self] at j
      exact (cocyclesMap1_apply _ _ _ _ _ _ _ _ _ (⟨a,u⟩ : H)).symm.trans j.symm
    rw [H1pi_eq_zero_iff,mem_B1_iff]
    by_cases all : ∀ a, a ∈ H
    · exact ⟨0,fun a => by rw [zero a (all a),smul_zero,sub_zero]⟩
    push Not at all
    obtain ⟨a,ha⟩ := all
    have f := (mem_Z1_iff.mp z.property).2
    have neg (a b : G) (h : a ∉ H) (k : b ∉ H) :
        a • z.val b = - z.val a := eq_neg_iff_add_eq_zero.mpr
      ((f a b).symm.trans (zero _ (outside _ _ h k)))
    obtain ⟨x,hx⟩ := step a ha (z.val a) ((neg a a ha ha).trans (eq_neg_iff_add_eq_zero.mpr (two _)).symm)
    refine ⟨x,fun b => ?_⟩
    by_cases k : b ∈ H
    · rw [fixed b k,sub_self,zero b k]
    have e := MulAction.injective a ((neg a b ha k).trans (neg a a ha ha).symm)
    have g : b • x = a • x := by
      apply MulAction.injective a
      change a • (b • x) = a • (a • x)
      rw [← mul_smul,← mul_smul,fixed _ (outside _ _ ha k),fixed _ (outside _ _ ha ha)]
    rw [g,e,hx]
end
end CasselsRelations.Arith

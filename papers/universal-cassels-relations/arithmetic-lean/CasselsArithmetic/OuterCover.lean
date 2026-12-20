module

public import CasselsArithmetic.SmallReduction
public import CasselsArithmetic.SlotRead

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f) (v : covered o r)

def retained {J : Type} (g : J → ℕ) (p : ℕ) : Prop :=
  p = 5 ∨ ∃ i, p = g i

def outerSlots {W V : WeierstrassCurve ℚ} [W.IsElliptic] [V.IsElliptic]
    (φ : Isogeny W.toAffine V.toAffine) {J : Type} (g : J → ℕ) (p : Nat.Primes) :
    AddSubgroup (LocalError φ (fp p)) := if retained g p.val then ⊤ else ⊥

omit [(Xcurve r D).IsElliptic] in
include h c s v in
theorem outer_scalar (p : ℕ) [Fact p.Prime] (out : ¬retained f p)
    {x : ℚ_[p]} (nx : x ≠ 0) :
    ∃ z : ℤ, z ≠ 0 ∧ hit (coeffA r D) (coeffB r D) (x*z) ∧
      ∀ q : ℕ, ∀ [Fact q.Prime], q ≠ p → ¬retained f q →
        hit (coeffA r D) (coeffB r D) (z:ℚ_[q]) := by
  have pr : p.Prime := Fact.out
  obtain ⟨z,k,m,l⟩ : ∃ z : ℤ, (z.natAbs = 1 ∨ z.natAbs = p) ∧
      (p ≠ 2 → (z:ZMod 4) = 1) ∧ hit (coeffA r D) (coeffB r D) (x*z) := by
    by_cases e : p = 2
    · subst p
      obtain ⟨z,a,b⟩ := dyadic_step (r:=r) (D:=D) nx
      exact ⟨z,a,fun t => (t rfl).elim,b⟩
    obtain ⟨z,a,b,g⟩ := signed_step h c s v (lt_of_le_of_ne pr.two_le (Ne.symm e))
      (fun t => out (.inl t)) (fun i t => out (.inr ⟨i,t⟩)) nx
    exact ⟨z,a,fun _ => b,g⟩
  have nz : z ≠ 0 := Int.natAbs_ne_zero.mp (by rcases k with k|k <;> rw [k];decide;exact pr.ne_zero)
  refine ⟨z,nz,l,?_⟩
  intro q inst ne qo
  by_cases a : q = 2
  · subst q
    have mod := (s.admissible.2.2.of_dvd o.dvd).trans o.class40
    have e := m (Ne.symm ne)
    exact (source_two c mod (by exact_mod_cast nz : (z:ℚ_[2]) ≠ 0) (.inl e)).mpr (one_mod_four e)
  have pq : q.Prime := inst.out
  have un : q.Coprime z.natAbs := by
    rcases k with k|k
    · rw [k];simp
    rw [k];exact (Nat.coprime_primes pq pr).mpr ne
  exact source_unit_hit h c s v (lt_of_le_of_ne pq.two_le (Ne.symm a))
    (fun t => qo (.inl t)) (fun i t => qo (.inr ⟨i,t⟩))
    (by exact_mod_cast nz) ⟨1,by rw [int_norm un,norm_one,one_pow]⟩

include d h c s v in
set_option maxHeartbeats 850000 in
/-- The principal correction for any discarded slot may disturb 5
and the split twist primes, but no other finite slot. -/
theorem outer_cover : PivotCover ψ τ (outerSlots ψ f) := by
  intro p y
  by_cases a : retained f p.val
  · refine ⟨0,by simp [outerSlots,a],fun q _ => ?_⟩
    rw [map_zero];exact (outerSlots ψ f q).zero_mem
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨η,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨x,nx,t⟩ := slot_read ψ d h.only_two.1 j τ p.val y
  obtain ⟨z,nz,hz,off⟩ := outer_scalar h c s v p.val a nx
  obtain ⟨b,e⟩ := intRow_exists ψ j nz
  refine ⟨b,?_,?_⟩
  · have r : y = diagonal ψ τ b (fp p) := (t z b e).mp hz
    rw [r,sub_self];exact zero_mem _
  intro q ne
  by_cases u : retained f q.val
  · simp [outerSlots,u]
  let _ : Fact q.val.Prime := ⟨q.property⟩
  have r : diagonal ψ τ b (fp q) = 0 :=
    (intRow_zero ψ d h.only_two.1 j τ e q.val).mpr (off q.val (fun k => ne (Subtype.ext k)) u)
  rw [r];exact zero_mem _

include d h c s v in
theorem outer_ext (a b : CompatibleReads ψ τ)
    (e : ∀ p : Nat.Primes, retained f p.val → a.val p = b.val p) : a = b := by
  apply pivot_ext ψ τ a b _ (outer_cover ψ τ d h c s v)
  intro p x hx
  by_cases k : retained f p.val
  · rw [e p k]
  simp [outerSlots,k] at hx
  rw [hx,map_zero,map_zero]

end
end CasselsRelations.Arith

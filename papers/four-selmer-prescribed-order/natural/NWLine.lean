import NWGalois

/-! Interpret the signed condition on generators as absence of a
Galois-stable cyclic subgroup of order four. -/
open TauCeti WeierstrassCurve
noncomputable section
namespace FourSelmer.Twist
variable {K : Type} [Field K] (W : WeierstrassCurve K)

lemma four_order {M : Type} [AddCommGroup M] (x : M) :
    addOrderOf x = 4 ↔ (4:ℕ) • x = 0 ∧ (2:ℕ) • x ≠ 0 := by
  constructor
  · intro h
    refine ⟨h ▸ addOrderOf_nsmul_eq_zero x,?_⟩
    rw [Ne,←addOrderOf_dvd_iff_nsmul_eq_zero,h]
    decide
  · exact fun h => addOrderOf_eq_prime_pow (p:=2) (n:=1) h.2 h.1

lemma four_multiple {M : Type} [AddCommGroup M] {x y : M}
    (h : addOrderOf x = 4) (p : y ∈ AddSubgroup.zmultiples x) (q : (2:ℕ) • y ≠ 0) :
    y = x ∨ y = -x := by
  obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp p
  have r (m : ℤ) (b : n%4=m%4) : n • x = m • x := by
    rw [zsmul_eq_zsmul_iff_modEq,h]
    exact b
  rcases show n%4=0%4 ∨ n%4=1%4 ∨ n%4=2%4 ∨ n%4=(-1)%4 by omega with e|e|e|e
  · rw [r 0 e,zero_smul,smul_zero] at q
    contradiction
  · exact Or.inl ((r 1 e).trans (one_smul ℤ x))
  · have t : (2:ℤ) • x = (2:ℕ) • x := by rw [two_smul ℤ,two_nsmul]
    rw [r 2 e,t,←mul_smul,show (2:ℕ)*2=4 by rfl, (four_order x).mp h |>.1] at q
    contradiction
  · exact Or.inr ((r (-1) e).trans (neg_one_smul ℤ x))

def Stable (x : W.PointCoeff) : Prop :=
  ∀ (σ : AbsoluteGaloisGroup K) (y : W.PointCoeff),
    y ∈ AddSubgroup.zmultiples x → σ • y ∈ AddSubgroup.zmultiples x

lemma stable_iff {x : W.PointCoeff} (h : addOrderOf x = 4) :
    Stable W x ↔ ∀ σ : AbsoluteGaloisGroup K, σ • x = x ∨ σ • x = -x := by
  constructor
  · intro g σ
    apply four_multiple h (g σ x (AddSubgroup.mem_zmultiples x))
    rw [two_nsmul,←smul_add,←two_nsmul,Ne,smul_eq_zero_iff_eq]
    exact ((four_order _).mp h).2
  · intro g σ y hy
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    rw [show σ • (n • x) = n • σ • x from
      map_zsmul (DistribMulAction.toAddEquiv W.PointCoeff σ) n x]
    apply AddSubgroup.zsmul_mem
    rcases g σ with f|f
    · rw [f];exact AddSubgroup.mem_zmultiples _
    rw [f];exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples _)

theorem noLine_iff : NoLine W ↔ ¬ ∃ x : W.PointCoeff, addOrderOf x = 4 ∧ Stable W x := by
  constructor
  · rintro a ⟨x,h,g⟩
    exact ((four_order _).mp h).2 (a _ ((four_order _).mp h).1 ((stable_iff W h).mp g))
  · intro h x p g
    by_contra e
    have f := (four_order x).mpr ⟨p,e⟩
    exact h ⟨x,f,(stable_iff W f).mpr g⟩

#print axioms noLine_iff
end FourSelmer.Twist

module

public import CasselsRelations.Layers

@[expose] public section

/-! First and last steps of the proof of Proposition 4.2. The equal-kernel
hypotheses belong to Lemma 3.1. The supply hypothesis is arithmetic. -/
namespace CasselsRelations
noncomputable section
open Module LinearMap

variable {U V I : Type} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [Fintype I]

theorem expand_rows (r : U →ₗ[F] (I → F)) (f : U →ₗ[F] V)
    (h : ker r ≤ ker f) : ∃ v : I → V, ∀ u, f u = ∑ p, r u p • v p := by
  classical
  obtain ⟨g,hg⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  obtain ⟨k,hk⟩ := (f.comp g).exists_extend
  let b := Pi.basisFun F I
  refine ⟨fun p => k (b p),fun u => ?_⟩
  have pick : r.rangeRestrict (g (r.rangeRestrict u)) = r.rangeRestrict u :=
    DFunLike.congr_fun hg _
  have eq : r (g (r.rangeRestrict u)) = r u := congrArg Subtype.val pick
  have hv := h (show g (r.rangeRestrict u) - u ∈ ker r by rw [mem_ker,map_sub,eq,sub_self])
  rw [mem_ker,map_sub,sub_eq_zero] at hv
  have hx : k (r u) = f (g (r.rangeRestrict u)) := DFunLike.congr_fun hk (r.rangeRestrict u)
  have hh := congrArg k (b.sum_repr (r u))
  simp only [map_sum, map_smul,b,Pi.basisFun_repr] at hh
  exact hv.symm.trans (hx.symm.trans hh.symm)

structure Rows (A : Flag U) (I : Type) where
  parity : U →ₗ[F] F
  ref : U
  odd : parity ref = 1
  m : ker parity →ₗ[F] (I → F)
  h : A.J →ₗ[F] (I → F)
  w : A.J₀ →ₗ[F] (I → F)
  mker : ∀ u : ker parity, m u = 0 ↔ u.val ∈ A.J
  hker : ∀ u : A.J, h u = 0 ↔ u.val ∈ A.J₀
  wker : ∀ u : A.J₀, w u = 0 ↔ u.val ∈ A.J₁

variable {A : Flag U} {T : Family U}

/-- Prime-indexed block values and one reference value. Only sums on the
indicated subspaces are required, not three unrestricted blocks on U. -/
def RowSupply (R : Rows A I) (T : Family U) : Prop :=
  ∀ (n r : ℕ), r ≤ n → Even (n-r) →
    ∀ (C : I → Upper n) (P : I → Rectangle n r) (E : I → Upper r) (base : Upper n),
    Set.Infinite {D | ∃ S, T n r D S ∧ (S R.ref).1 = base ∧
      (∀ u : ker R.parity, (S u.val).1 = ∑ p, R.m u p • C p) ∧
      (∀ u : A.J, (S u.val).2.1 = ∑ p, R.h u p • P p) ∧
      (∀ u : A.J₀, (S u.val).2.2 = ∑ p, R.w u p • E p)}

theorem realization_of_rows (R : Rows A I) (supply : RowSupply R T) : Realization A T := by
  intro n r le ev C P E hc hp he
  obtain ⟨c,ec⟩ := expand_rows R.m (C.domRestrict (ker R.parity)) (fun x hx =>
    hc ((R.mker x).mp hx))
  obtain ⟨p,ep⟩ := expand_rows R.h (P.domRestrict A.J) (fun x hx =>
    hp ((R.hker x).mp hx))
  obtain ⟨e,ee⟩ := expand_rows R.w (E.domRestrict A.J₀) (fun x hx =>
    he ((R.wker x).mp hx))
  refine (supply n r le ev c p e (C R.ref)).mono ?_
  rintro D ⟨S,t,base,f,g,k⟩
  refine ⟨S,t,?_,fun u hu => (g ⟨u,hu⟩).trans (ep ⟨u,hu⟩).symm,
    fun u hu => (k ⟨u,hu⟩).trans (ee ⟨u,hu⟩).symm⟩
  intro u
  have z : u - R.parity u • R.ref ∈ ker R.parity := by
    rw [mem_ker,map_sub,map_smul,R.odd,smul_eq_mul,mul_one,sub_self]
  have eq := (f ⟨_,z⟩).trans (ec ⟨_,z⟩).symm
  change (S (u - R.parity u • R.ref)).1 = C (u - R.parity u • R.ref) at eq
  simpa only [map_sub,map_smul,Prod.fst_sub,Prod.smul_fst,base,sub_left_inj] using eq

end
end CasselsRelations

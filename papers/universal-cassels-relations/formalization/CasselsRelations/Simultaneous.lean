module

public import CasselsRelations.Layers
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Theorem 1.2 as a consequence of the three simultaneous prescriptions.
Everything here is finite linear algebra, except for the explicit hypothesis
`Realization A T`. -/
namespace CasselsRelations
noncomputable section
open Module LinearMap

variable {U V : Type} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Pad the source to the dimension of the target. -/
theorem embed_of_dim (h : finrank F U ≤ finrank F V) :
    ∃ f : U →ₗ[F] V, Function.Injective f := by
  let W := Vec (finrank F V - finrank F U)
  have he : finrank F (U × W) = finrank F V := by
    rw [finrank_prod]
    simp only [W,Vec,finrank_pi,Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq (R := F) (U × W) V he
  exact ⟨e.toLinearMap.comp (inl F U W), e.injective.comp inl_injective⟩

/-- A separating map on a subquotient, extended to the ambient space. -/
theorem test_on (L M : Submodule F U) (sub : L ≤ M)
    (size : finrank F M - finrank F L ≤ finrank F V) :
    ∃ f : U →ₗ[F] V, L ≤ ker f ∧ ∀ u ∈ M, f u = 0 → u ∈ L := by
  let N := L.comap M.subtype
  have dimN : finrank F N = finrank F L := by
    rw [← M.finrank_map_subtype_eq N]
    have eq : N.map M.subtype = L := by
      unfold N
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr sub]
    rw [eq]
  have dimQ : finrank F (M ⧸ N) ≤ finrank F V := by
    have h := N.finrank_quotient_add_finrank
    omega
  obtain ⟨g,ig⟩ := embed_of_dim dimQ
  obtain ⟨f,hf⟩ := (g.comp N.mkQ).exists_extend
  have key (u : U) (hu : u ∈ M) : f u = 0 ↔ u ∈ L := by
    have hh := DFunLike.congr_fun hf (⟨u,hu⟩ : M)
    change f u = g (N.mkQ ⟨u,hu⟩) at hh
    rw [hh, g.map_eq_zero_iff ig, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨f, fun u hu => (key u (sub hu)).mpr hu, fun u h => (key u h).mp⟩

variable {A : Flag U} {T : Family U}

def ExactAt (T : Family U) (L : Submodule F U) (n r : ℕ) : Set ℕ :=
  {D | ∃ S, T n r D S ∧ ker S = L}

theorem simultaneous (realize : Realization A T) {n r : ℕ} (le : r ≤ n) (ev : Even (n-r))
    (a : finrank F U - finrank F A.J ≤ n.choose 2)
    (b : finrank F A.J - finrank F A.J₀ ≤ n*r)
    (c : finrank F A.J₀ - finrank F A.J₁ ≤ r.choose 2) :
    (ExactAt T A.J₁ n r).Infinite := by
  obtain ⟨C,hc,ic⟩ := test_on (V := Upper n) A.J ⊤ le_top
    (by simpa only [finrank_top,dim_upper] using a)
  obtain ⟨P,hp,ip⟩ := test_on (V := Rectangle n r) A.J₀ A.J A.first
    (by rwa [dim_rectangle])
  obtain ⟨E,he,ie⟩ := test_on (V := Upper r) A.J₁ A.J₀ A.second
    (by rwa [dim_upper])
  refine (realize n r le ev C P E hc hp he).mono ?_
  rintro D ⟨S,t,f,g,k⟩
  refine ⟨S,t,?_⟩
  ext u
  rw [mem_ker]
  constructor
  · intro z
    have j := ic u (Submodule.mem_top) (by rw [← f,z]; rfl)
    have j₀ := ip u j (by rw [← g u j,z]; rfl)
    exact ie u j₀ (by rw [← k u j₀,z]; rfl)
  · intro j₁
    have j₀ := A.second j₁
    have j := A.first j₀
    exact Prod.ext ((f u).trans (hc j)) (Prod.ext ((g u j).trans (hp j₀))
      ((k u j₀).trans (he j₁)))

omit [FiniteDimensional F U] in
/-- With r=0 the first block exhausts the pairing. If J=J₁ this prescribes
an arbitrary map out of the quotient by the universal relations. -/
theorem prescribe_even (realize : Realization A T) {d : ℕ} (ev : Even d)
    (C : (U ⧸ A.J) →ₗ[F] Upper d) :
    Set.Infinite {D | ∃ S, T d 0 D S ∧ ∀ u, S u = (C (A.J.mkQ u),0,0)} := by
  refine (realize d 0 (Nat.zero_le d) ev (C.comp A.J.mkQ) 0 0 ?_ (by simp) (by simp)).mono ?_
  · intro u hu
    rw [mem_ker,comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hu,map_zero]
  · rintro D ⟨S,t,f,_,_⟩
    refine ⟨S,t,fun u => Prod.ext (f u) (Prod.ext ?_ ?_)⟩
    · funext i; exact Fin.elim0 i.2
    · funext i; exact Fin.elim0 i.1

theorem block_dimension (n r : ℕ) : finrank F (Blocks n r) = (n+r).choose 2 := by
  rw [finrank_prod,finrank_prod,dim_upper,dim_rectangle,dim_upper]
  simp only [Nat.choose_two_right]
  have h (x : ℕ) : 2 * (x * (x-1) / 2) + x = x*x := by
    rw [← Nat.choose_two_right]
    induction x with
    | zero => decide
    | succ x ih =>
      rw [Nat.choose, Nat.choose_one_right]
      nlinarith
  have h₁ := h n
  have h₂ := h r
  have h₃ := h (n+r)
  nlinarith

theorem dimension_obstruction {n r : ℕ} (S : U →ₗ[F] Blocks n r) :
    finrank F U - finrank F (ker S) ≤ (n+r).choose 2 := by
  have h := (range S).finrank_le
  rw [block_dimension] at h
  have := S.finrank_range_add_finrank_ker
  omega

end
end CasselsRelations

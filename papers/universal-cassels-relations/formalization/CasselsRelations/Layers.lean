module

public import CasselsRelations.Forms

@[expose] public section

/-!
Two logically separate inputs from the paper:
* Constraints: vanishing on the three successive blocks for a fixed twist.
* Realization: Proposition 4.2 in coordinates. The last two maps are linear
  extensions to U. Only their values on J, respectively J₀, are prescribed.
No assertion that such arithmetic data exist is made here.
-/
namespace CasselsRelations
noncomputable section
open Module LinearMap

abbrev Upper (n : ℕ) := Slot n → F
theorem dim_upper (n : ℕ) : finrank F (Upper n) = n.choose 2 :=
  (LinearEquiv.ofBijective (entry n) ⟨entry_injective n,entry_surjective n⟩).finrank_eq.symm.trans
    (dim_alt n)

abbrev Rectangle (n r : ℕ) := Fin n × Fin r → F
theorem dim_rectangle (n r : ℕ) : finrank F (Rectangle n r) = n*r := by
  simp [Rectangle]

abbrev Blocks (n r : ℕ) := Upper n × Rectangle n r × Upper r

variable {U : Type} [AddCommGroup U] [Module F U]

structure Flag (U : Type) [AddCommGroup U] [Module F U] where
  J : Submodule F U
  J₀ : Submodule F U
  J₁ : Submodule F U
  first : J₀ ≤ J
  second : J₁ ≤ J₀

/-- T n r D S means that the three blocks of the sum for twist D in
some compatible bases are given by S. D may admit several choices. -/
abbrev Family (U : Type) [AddCommGroup U] [Module F U] :=
  (n r D : ℕ) → (U →ₗ[F] Blocks n r) → Prop

def Constraints (A : Flag U) (T : Family U) : Prop :=
  ∀ {n r D} {S : U →ₗ[F] Blocks n r}, T n r D S → r ≤ n ∧ Even (n-r) ∧
    (∀ u ∈ A.J, (S u).1 = 0) ∧
    (∀ u ∈ A.J₀, (S u).2.1 = 0) ∧
    (∀ u ∈ A.J₁, (S u).2.2 = 0)

def Realization (A : Flag U) (T : Family U) : Prop :=
  ∀ (n r : ℕ), r ≤ n → Even (n-r) →
    ∀ (C : U →ₗ[F] Upper n) (P : U →ₗ[F] Rectangle n r) (E : U →ₗ[F] Upper r),
    A.J ≤ ker C → A.J₀ ≤ ker P → A.J₁ ≤ ker E →
    Set.Infinite {D | ∃ S, T n r D S ∧
      (∀ u, (S u).1 = C u) ∧ (∀ u ∈ A.J, (S u).2.1 = P u) ∧
      (∀ u ∈ A.J₀, (S u).2.2 = E u)}

def Detect (T : Family U) (d : ℕ) (u : U) : Set ℕ :=
  {D | ∃ n r S, n+r = d ∧ T n r D S ∧ S u ≠ 0}

variable {A : Flag U} {T : Family U}

theorem universal (h : Constraints A T) {u : U} (hu : u ∈ A.J₁)
    {n r D S} (t : T n r D S) : S u = 0 := by
  obtain ⟨_,_,f,g,k⟩ := h t
  exact Prod.ext (f _ (A.first (A.second hu))) (Prod.ext (g _ (A.second hu)) (k _ hu))

theorem plane (h : Constraints A T) {u : U} (hu : u ∈ A.J₀)
    {n r D S} (t : T n r D S) (d : n+r = 2) : S u = 0 := by
  obtain ⟨le,_,f,g,_⟩ := h t
  have hem : IsEmpty (Slot r) := ⟨fun ⟨j,i⟩ => by
    have := i.isLt
    have := j.isLt
    omega⟩
  exact Prod.ext (f _ (A.first hu)) (Prod.ext (g _ hu)
    (funext fun i => (hem.false i).elim))

private theorem separate (L : Submodule F U) {u : U} (hu : u ∉ L)
    (V : Type) [AddCommGroup V] [Module F V] (v : V) (hv : v ≠ 0) :
    ∃ f : U →ₗ[F] V, L ≤ ker f ∧ f u ≠ 0 := by
  have h : L.mkQ u ≠ 0 := by simpa [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] using hu
  obtain ⟨g,hg⟩ := Projective.exists_dual_eq_one F h
  refine ⟨(g.comp L.mkQ).smulRight v, ?_, ?_⟩
  · intro x hx
    have hz : L.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
    simp [mem_ker, hz]
  · change g (L.mkQ u) • v ≠ 0
    rw [hg, one_smul]; exact hv

private theorem upper_one : (1 : Upper 2) ≠ 0 := fun h =>
  one_ne_zero (α := F) (congrFun h ⟨1,⟨0,by decide⟩⟩)

theorem detect_two (realize : Realization A T) {u : U} (hu : u ∉ A.J₀) :
    (Detect T 2 u).Infinite := by
  by_cases hj : u ∈ A.J
  · have hm : (1 : Rectangle 1 1) ≠ 0 := fun h => one_ne_zero (α := F) (congrFun h (0,0))
    obtain ⟨f,hf,ne⟩ := separate A.J₀ hu _ 1 hm
    refine (realize 1 1 le_rfl (by decide) 0 f 0 (by simp) hf (by simp)).mono ?_
    rintro D ⟨S,t,_,hp,_⟩
    refine ⟨1,1,S,rfl,t,fun z => ne ?_⟩
    rw [← hp u hj,z]; rfl
  · obtain ⟨f,hf,ne⟩ := separate A.J hj _ 1 upper_one
    refine (realize 2 0 (by decide) (by decide) f 0 0 hf (by simp) (by simp)).mono ?_
    rintro D ⟨S,t,hc,_,_⟩
    refine ⟨2,0,S,rfl,t,fun z => ne ?_⟩
    rw [← hc u,z]; rfl

theorem detect_four (realize : Realization A T) {u : U} (hu : u ∈ A.J₀) (hn : u ∉ A.J₁) :
    (Detect T 4 u).Infinite := by
  obtain ⟨f,hf,ne⟩ := separate A.J₁ hn _ 1 upper_one
  refine (realize 2 2 le_rfl (by decide) 0 0 f (by simp) (by simp) hf).mono ?_
  rintro D ⟨S,t,_,_,he⟩
  refine ⟨2,2,S,rfl,t,fun z => ne ?_⟩
  rw [← he u hu,z]; rfl

/-- Theorem 1.1 conditional on the two arithmetic inputs above. -/
theorem classification (h : Constraints A T) (hr : Realization A T) (u : U) :
    (Detect T 2 u = ∅ ↔ u ∈ A.J₀) ∧
    (Detect T 2 u = ∅ ∧ Detect T 4 u = ∅ ↔ u ∈ A.J₁) ∧
    ((∀ n r D S, T n r D S → S u = 0) ↔ u ∈ A.J₁) := by
  have first : Detect T 2 u = ∅ ↔ u ∈ A.J₀ := by
    constructor
    · intro e
      by_contra z
      exact (detect_two hr z).nonempty.ne_empty e
    · intro hz
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨_,_,_,d,t,ne⟩
      exact ne (plane (T := T) h hz t d)
  have allD (hu : ∀ n r D S, T n r D S → S u = 0) (d : ℕ) : Detect T d u = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨_,_,_,_,t,ne⟩
    exact ne (hu _ _ _ _ t)
  have both (e : Detect T 2 u = ∅) (f : Detect T 4 u = ∅) : u ∈ A.J₁ := by
    by_contra z
    exact (detect_four hr (first.mp e) z).nonempty.ne_empty f
  have univ (hu : u ∈ A.J₁) : ∀ n r D S, T n r D S → S u = 0 :=
    fun _ _ _ _ => universal (T := T) h hu
  exact ⟨first,⟨fun e => both e.1 e.2,fun z => ⟨allD (univ z) 2,allD (univ z) 4⟩⟩,
    ⟨fun z => both (allD z 2) (allD z 4),univ⟩⟩

end
end CasselsRelations

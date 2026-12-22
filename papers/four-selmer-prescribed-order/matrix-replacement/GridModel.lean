import IntegerCells

/-! Lift residue estimates on individual integer sets to the disjoint
union, preserving a common test on every occurrence of the same prime. -/
open Finset Real FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Grid
variable {n h : ℕ} {X Y : ℝ} {Q : Finset ℕ} {y : Part (n+1) h} {w : Trace y}
  {e : Column y} {g : Grid w} {b : ℕ → w.Θ → ℕ → ℂ} {c : ℕ → ℂ}

def IntegerCounts (g : Grid w) (Q : Finset ℕ) : Prop :=
  ∀ r, ∀ B : ℕ → ℕ → ℂ, (∀ q z, ‖B q z‖ ≤ 1) →
    ∀ s : Slot g.k → Q, hasSingleton s →
    (∀ x ∈ g.T r, ∃ j, g.χ r (s j).val x = 0) ∨
      residueModel s (g.T r) (g.wt r)
        (fun q x => B q.val (g.addr r q.val x) * g.χ r q.val x) (g.err r)

def byGroup (g : Grid w) (r : g.Γ) := g.allPoints.filter
  (fun z => Fintype.equivFin g.Γ z.1 = Fintype.equivFin g.Γ r)

@[simp] lemma mem_by (r : g.Γ) (z : g.Γ × g.A) :
    z ∈ g.byGroup r ↔ z.2 ∈ g.T z.1 ∧ z.1 = r := by
  simp [byGroup]

lemma byGroup_mass {R : Type} [DecidableEq R] (r : g.Γ) (proj : g.A → R) (l : R) :
    fiberMass (g.byGroup r) (fun x => g.wt x.1 x.2) (fun x => proj x.2) l =
      fiberMass (g.T r) (g.wt r) proj l := by
  symm
  refine sum_bij (fun x _ => (r,x)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simpa only [mem_filter,mem_by,and_true] using hx
  · exact fun _ _ _ _ he => congrArg Prod.snd he
  · rintro ⟨j,x⟩ hx
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    obtain ⟨ht,rfl⟩ := (mem_by _ _).mp hm
    exact ⟨_,mem_filter.mpr ⟨ht,he⟩,rfl⟩

theorem groups (H : g.IntegerCounts Q) (hb : ∀ q θ z, ‖b q θ z‖ ≤ 1)
    {s : Slot g.k → Q} (hs : hasSingleton s) :
    groupCondition (g.asCell b c).T (g.asCell b c).w ((g.asCell b c).test Q)
      (g.asCell b c).g (g.asCell b c).d s := by
  intro j
  obtain ⟨r,rfl⟩ := (Fintype.equivFin g.Γ).surjective j
  let U := g.byGroup r
  let T (q : Q) (x : g.Γ × g.A) := g.test b x.1 q.val x.2
  change (∀ x ∈ U, ∃ a, T (s a) x = 0) ∨ residueModel s U
    (fun x => g.wt x.1 x.2) T (g.err ((Fintype.equivFin g.Γ).symm (Fintype.equivFin g.Γ r)))
  rw [Equiv.symm_apply_apply]
  rcases H r (fun q z => b q (g.lab r) z) (fun _ _ => hb _ _ _) s hs with hv|hm
  · left
    rintro ⟨u,x⟩ hx
    have ht := (mem_by _ _).mp hx
    change x ∈ g.T u ∧ u=r at ht
    obtain ⟨ht,rfl⟩ := ht
    obtain ⟨a,ha⟩ := hv x ht
    exact ⟨a,by simp [T,test,ha]⟩
  · right
    obtain ⟨R,_,_,proj,m,χ,hproj,hχ,sw,herr⟩ := hm
    refine ⟨R,inferInstance,inferInstance,fun x => proj x.2,m,χ,?_,hχ,sw,?_⟩
    · rintro ⟨u,x⟩ hx a
      have ht := (mem_by _ _).mp hx
      change x ∈ g.T u ∧ u=r at ht
      obtain ⟨ht,rfl⟩ := ht
      exact hproj _ ht a
    · simp_rw [show U = g.byGroup r from rfl,byGroup_mass]
      exact herr

lemma valid_cell (f : g.Fits Q X Y e) (H : g.IntegerCounts Q)
    (hb : ∀ q θ z, ‖b q θ z‖ ≤ 1) (hc : ∀ p ∈ w.S, ‖c p‖ ≤ 1) :
    (g.asCell b c).Valid Q h X Y := by
  refine ⟨f.size,f.zmax,fun x hx => f.nonneg _ _ ((mem_allPoints _ _).mp hx),
    fun p hp => (mem_allPoints _ _).mpr (f.selected p hp),f.major,?_,hc,?_,
    fun _ => f.errpos _,g.k,g.a,g.σ,f.scale,f.saving,?_,?_,fun _ hs => groups H hb hs⟩
  · intro p hp p' hp' he
    exact f.unique p hp p' hp' (congrArg Prod.fst he) (congrArg Prod.snd he)
  · intro q x hx
    change ‖g.test b x.1 q.val x.2‖ ≤ _
    rw [test,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb _ _ _)).trans
      (f.small _ q.val q.property _ ((mem_allPoints _ _).mp hx))
  · exact (sum_points g g.wt).trans_le f.mass
  · exact ((Fintype.equivFin g.Γ).symm.sum_comp g.err).trans_le f.total

def IntegerInputs (Q : Finset ℕ) (X Y : ℝ) (w : Trace y) : Prop :=
  ∀ e : Column y, ∃ g : Grid w, g.Fits Q X Y e ∧ g.IntegerCounts Q

theorem extends_of_integer (H : IntegerInputs Q X Y w)
    (hw : ∀ p ∈ w.S, ∀ q ∈ Q, ‖w.moving p q‖ ≤ 1) : Extends Q h X Y w := by
  intro e b hb c hc
  obtain ⟨g,f,he⟩ := H e
  exact ⟨g.asCell b c,valid_cell f he hb hc, fun _ => f.bound hb hc hw⟩

#print axioms groups
#print axioms extends_of_integer
end FourSelmer.Chart.Grid

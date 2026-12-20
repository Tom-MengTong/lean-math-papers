module

public import CasselsRelations.Certificates
public import CasselsRelations.Simultaneous

@[expose] public section

/-! Identify the flags on the actual two lists and separate the finite dimension
obstruction from its arithmetic attainment. -/
namespace CasselsRelations
noncomputable section
open Module LinearMap

abbrev Coeff (rs : List Row) := Index rs → F

def selected {rs : List Row} (x : Coeff rs) : Finset (Index rs) :=
  Finset.univ.filter fun i => x i ≠ 0

def line (rs : List Row) : Submodule F (Coeff rs) := Submodule.span F {(1 : Coeff rs)}

theorem line_iff {rs : List Row} (x : Coeff rs) :
    x ∈ line rs ↔ selected x = ∅ ∨ selected x = Finset.univ := by
  have binary : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rw [line,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    rcases binary a with rfl|rfl <;> simp [selected]
  · rintro (e | e)
    · refine ⟨0,?_⟩
      rw [zero_smul]
      funext i
      have h := Finset.filter_eq_empty_iff.mp e (Finset.mem_univ i)
      exact (not_not.mp h).symm
    · refine ⟨1,?_⟩
      rw [one_smul]
      funext i
      exact ((binary (x i)).resolve_left
        (Finset.filter_eq_self.mp e i (Finset.mem_univ i))).symm

def sameLine (rs : List Row) : Flag (Coeff rs) :=
  ⟨line rs,line rs,line rs,le_rfl,le_rfl⟩

theorem line_dim {rs : List Row} (pos : 0 < rs.length) :
    finrank F (line rs) = 1 :=
  finrank_span_singleton (fun h => one_ne_zero (α := F) (congrFun h ⟨0,pos⟩))

def IsFlag (rs : List Row) : Prop :=
  ∀ (L : Type) [Field L] (g : L), g*g = 5 → ∀ x : Coeff rs,
    (EvenNorm rs (selected x) ↔ x ∈ (sameLine rs).J) ∧
    (Oriented g rs (selected x) ↔ x ∈ (sameLine rs).J₀) ∧
    (Final g rs (selected x) ↔ x ∈ (sameLine rs).J₁)

theorem Certificate.flag {rs : List Row} {d : ℕ} (c : Certificate rs d) : IsFlag rs := by
  intro L _ g hg x
  exact ⟨(c.norm _).trans (line_iff x).symm,
    (c.oriented L g hg _).trans (line_iff x).symm,
    (c.finalTest L g hg _).trans (line_iff x).symm⟩

/-- Exact lower bound and an abstract family of alternating forms attaining it.
The second conjunct does not assert that the forms come from twists. -/
def Optimal (rs : List Row) (d : ℕ) : Prop :=
  (∀ (n r : ℕ) (S : Coeff rs →ₗ[F] Blocks n r), Even (n+r) →
    ker S = line rs → d ≤ n+r) ∧
  Even d ∧ ∃ f : Coeff rs →ₗ[F] Upper d, ker f = line rs

private theorem optimal {rs : List Row} {d : ℕ} (pos : 0 < rs.length) (ev : Even d)
    (small : (d-2).choose 2 < rs.length-1)
    (large : rs.length-1 ≤ d.choose 2) : Optimal rs d := by
  have dim : finrank F (Coeff rs) = rs.length := by simp [Coeff, Index]
  refine ⟨?_,ev,?_⟩
  · intro n r S h eq
    have hb := dimension_obstruction S
    rw [eq,dim,line_dim pos] at hb
    by_contra! lt
    have hl : n+r ≤ d-2 := by
      rw [Nat.even_iff] at ev h
      omega
    exact small.not_ge (hb.trans (Nat.choose_le_choose 2 hl))
  · obtain ⟨f,hf,h⟩ := test_on (V := Upper d) (line rs) ⊤ le_top
      (by rw [finrank_top, dim, line_dim pos, dim_upper]; exact large)
    exact ⟨f,le_antisymm (fun x hx => h x Submodule.mem_top hx) hf⟩

theorem Optimal.attain {rs : List Row} {d : ℕ} (opt : Optimal rs d)
    {T : Family (Coeff rs)} (realize : Realization (sameLine rs) T) :
    (ExactAt T (line rs) d 0).Infinite := by
  obtain ⟨_,hd,C,hc⟩ := opt
  refine (realize d 0 (Nat.zero_le _) hd C 0 0 (le_of_eq hc.symm)
    (by simp) (by simp)).mono ?_
  rintro D ⟨S,t,f,_,_⟩
  refine ⟨S,t,?_⟩
  ext x
  rw [← hc,mem_ker,mem_ker,← f]
  constructor
  · intro e; rw [e]; rfl
  · intro e
    exact Prod.ext e (Prod.ext (funext fun p => Fin.elim0 p.2) (funext fun p => Fin.elim0 p.1))

theorem list42 : IsFlag L42.rows ∧ Optimal L42.rows 10 :=
  ⟨L42.certificate.flag,optimal (by rw [L42.size]; decide) (by decide)
    (by rw [L42.size]; decide) (by rw [L42.size]; decide)⟩

theorem list76 : IsFlag L76.rows ∧ Optimal L76.rows 14 :=
  ⟨L76.certificate.flag,optimal (by rw [L76.size]; decide) (by decide)
    (by rw [L76.size]; decide) (by rw [L76.size]; decide)⟩

end
end CasselsRelations

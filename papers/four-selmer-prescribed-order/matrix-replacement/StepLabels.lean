import SourceParts
/-! Factor the step coefficient through the displayed data. These
hypotheses refer only to the matrices and labels, never to a test. -/
open Finset FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart
variable {n h : ℕ}

structure Public (n : ℕ) where
  a : ℕ
  b : ℕ
  i : Fin a ↪o Fin n
  j : Fin b ↪o Fin n
  R : Mixed a b

def Frame.view (d : Frame n) : Public n :=
  ⟨d.a,d.b,d.left,d.right,mixed d.B⟩
def Public.look (d : Public n) (u : Test) (s : ℕ) :=
  evaluate d.i d.j d.R (u s (d.a+d.b))

/-- The active later columns are read from the tuple in replacement order.
Neither earlier bits nor the current signs occur in this compatibility check. -/
def agree (i : Fin n) (d d' : Frame n) :=
  d.view = d'.view ∧ ∀ r j, i < r → active d r j → d.data r j = d'.data r j

theorem agree.amplitude_eq {d d' : Frame n} {i : Fin n} (h : agree i d d')
    (u : Test) (s : ℕ) (v : Bits (Side n)) : amplitude d s u i v = amplitude d' s u i v := by
  have he : d.probe u s = d'.probe u s := congrArg (fun c : Public n => c.look u s) h.1
  rw [amplitude,amplitude,later_congr h.2,he]

/-- Factor any function constant on the fibers through its displayed arguments,
setting it to zero at unused values. -/
theorem descend {A B : Type} (P : Set A) (g : A → B) (f : A → ℂ)
    (hf : ∀ x ∈ P, ‖f x‖ ≤ 1)
    (he : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y) :
    ∃ F : B → ℂ, (∀ b, ‖F b‖ ≤ 1) ∧ ∀ x ∈ P, F (g x) = f x := by
  let pt (b : B) := ∃ x ∈ P, g x = b
  let F (b : B) := if h : pt b then f h.choose else 0
  refine ⟨F,fun b => ?_,fun x hx => ?_⟩
  · unfold F
    split
    · next h => exact hf _ h.choose_spec.1
    · simp
  · have hh : pt (g x) := ⟨x,hx,rfl⟩
    rw [show F (g x) = f hh.choose by simp only [F,dite_eq_left hh]]
    exact he _ hh.choose_spec.1 x hx hh.choose_spec.2

variable {P Q : Finset ℕ} {D : Data (n+1)} {G : List ℕ → Finset ℕ}
  {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ}

def ins (C : Cut (n+1) h) (y : Part (n+1) h) (r : List ℕ) (q : ℕ) :=
  putAt (C.pos y) (r,q)

def uses (Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (y : Part (n+1) h) (r : List ℕ) (q p : ℕ) :=
  ins C y r q ∈ tuples (n+1) Q ∧ hit G D i v C y (ins C y r q) p

/-- Labels and denominators for a single deleted tuple. A vector of symbols
may vary with q. The label, support and borrowed factor are functions of p only. -/
structure Trace (y : Part (n+1) h) where
  Θ : Type
  S : Finset ℕ
  lab : ℕ → Θ
  col : ℕ → ℕ → Column y
  fixed : ℕ → ℂ
  moving : ℕ → ℕ → ℂ

def Trace.arg (w : Trace y) (q p : ℕ) := (w.lab p, p%q, w.col p q)

structure Compatible (P Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (y : Part (n+1) h) (r : List ℕ) (w : Trace y) : Prop where
  sub : w.S ⊆ P
  cover : ∀ q ∈ Q, ∀ p ∈ P, uses Q G D i v C y r q p → p ∈ w.S
  fixed_le : ∀ p ∈ w.S, ‖w.fixed p‖ ≤ 1
  moving_le : ∀ p ∈ w.S, ∀ q ∈ Q, ‖w.moving p q‖ ≤ 1
  sign : ∀ q ∈ Q, ∀ p ∈ w.S, uses Q G D i v C y r q p →
    phase (D (ins C y r q) p) i v = w.fixed p * w.moving p q
  determine : ∀ q ∈ Q, ∀ p ∈ w.S, ∀ p' ∈ w.S, w.arg q p = w.arg q p' →
    uses Q G D i v C y r q p → uses Q G D i v C y r q p' ∧ t p = t p' ∧
      agree i (D (ins C y r q) p) (D (ins C y r q) p')

def amplitudeAt (Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (y : Part (n+1) h) (r : List ℕ) (u : Test) (q p : ℕ) :=
  if uses Q G D i v C y r q p then amplitude (D (ins C y r q) p) (t p) u i v else 0

theorem Compatible.coeff {w : Trace y} (H : Compatible P Q G D t i v C y r w)
    {u : Test} (hu : bounded u) :
    ∃ F : ℕ → w.Θ × ℕ × Column y → ℂ,
      (∀ q z, ‖F q z‖ ≤ 1) ∧
      ∀ q ∈ Q, ∀ p ∈ w.S, F q (w.arg q p) = amplitudeAt Q G D t i v C y r u q p := by
  have hq (q : ℕ) : ∃ f : w.Θ × ℕ × Column y → ℂ, (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ _ : q ∈ Q, ∀ p ∈ w.S, f (w.arg q p) = amplitudeAt Q G D t i v C y r u q p := by
    by_cases e : q ∈ Q
    · obtain ⟨f,hf,he⟩ := descend (w.S : Set ℕ) (w.arg q)
        (amplitudeAt Q G D t i v C y r u q)
        (fun p _ => by unfold amplitudeAt; split; exact amp_le _ _ hu; simp)
        (by
          intro p hp p' hp' h
          have he : uses Q G D i v C y r q p ↔ uses Q G D i v C y r q p' :=
            ⟨fun a => (H.determine q e p hp p' hp' h a).1,
             fun a => (H.determine q e p' hp' p hp h.symm a).1⟩
          by_cases a : uses Q G D i v C y r q p
          · obtain ⟨b,ht,hh⟩ := H.determine q e p hp p' hp' h a
            rw [amplitudeAt,ite_eq_left a,amplitudeAt,ite_eq_left b,ht,hh.amplitude_eq]
          · simp [amplitudeAt,a,mt he.mpr a])
      exact ⟨f,hf,fun _ => he⟩
    · exact ⟨fun _ => 0,fun _ => by simp,fun a => (e a).elim⟩
  choose F hf he using hq
  exact ⟨F,hf,he⟩

#print axioms agree.amplitude_eq
#print axioms Compatible.coeff
end FourSelmer.Chart

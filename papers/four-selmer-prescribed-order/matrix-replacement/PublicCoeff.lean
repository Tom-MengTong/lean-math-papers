import PublicParts

/-! Factor the arbitrary test through the same finite row labels. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
open scoped Classical
namespace FourSelmer.Chart.Observe
variable {n h : ℕ} {l k : ℤ}
variable {P Q : Finset ℕ} {D : Data (n+1)} {G : List ℕ → Finset ℕ}
  {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ}


/-- Agreement of row labels recovers the old and new columns and residues.
No assertion about the test or a Fourier estimate occurs here. -/
structure Seen (Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (l k : ℤ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (y : Part (n+1) h) (r : List ℕ) (w : Trace y) : Prop where
  pool : Pool8 h Q
  same : ∀ q ∈ Q, ∀ p ∈ w.S, ∀ p' ∈ w.S, w.arg q p = w.arg q p' →
    uses Q G D i v C y r q p → Same l k (t p) (ins C y r q) p p'

def amplitudeAt (Q : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (l k : ℤ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (y : Part (n+1) h) (r : List ℕ) (u : Test (n+1)) (q p : ℕ) :=
  if uses Q G D i v C y r q p then amp u l k (ins C y r q) (t p) p (D (ins C y r q) p) i v else 0

theorem coeff {w : Trace y} (H : Compatible P Q G D t i v C y r w)
    (vis : Seen Q G D t l k i v C y r w)
    {u : Test (n+1)} (hu : bounded u) :
    ∃ F : ℕ → w.Θ × ℕ × Column y → ℂ,
      (∀ q z, ‖F q z‖ ≤ 1) ∧
      ∀ q ∈ Q, ∀ p ∈ w.S, F q (w.arg q p) = amplitudeAt Q G D t l k i v C y r u q p := by
  have hq (q : ℕ) : ∃ f : w.Θ × ℕ × Column y → ℂ, (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ _ : q ∈ Q, ∀ p ∈ w.S, f (w.arg q p) = amplitudeAt Q G D t l k i v C y r u q p := by
    by_cases e : q ∈ Q
    · obtain ⟨f,hf,he⟩ := descend (w.S : Set ℕ) (w.arg q)
        (amplitudeAt Q G D t l k i v C y r u q)
        (fun p _ => by unfold amplitudeAt; split; exact amp_le hu; simp)
        (by
          intro p hp p' hp' h
          have he : uses Q G D i v C y r q p ↔ uses Q G D i v C y r q p' :=
            ⟨fun a => (H.determine q e p hp p' hp' h a).1,
             fun a => (H.determine q e p' hp' p hp h.symm a).1⟩
          by_cases a : uses Q G D i v C y r q p
          · obtain ⟨b,ht,hh⟩ := H.determine q e p hp p' hp' h a
            rw [amplitudeAt,ite_eq_left a,amplitudeAt,ite_eq_left b,← ht]
            exact amp_eq u vis.pool a.1 hh (vis.same q e p hp p' hp' h a) _
          · simp [amplitudeAt,a,mt he.mpr a])
      exact ⟨f,hf,fun _ => he⟩
    · exact ⟨fun _ => 0,fun _ => by simp,fun a => (e a).elim⟩
  choose F hf he using hq
  exact ⟨F,hf,he⟩


#print axioms coeff
end FourSelmer.Chart.Observe

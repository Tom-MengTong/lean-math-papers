import NormReplacement
import ConicWitness
import JointWitness

/-! Build the moving trace from the two internal pairing-evaluation
formulas. Multiplicativity is only applied to the norm product, never
to a claim that the moving prime alone is a Selmer class. -/
open Finset FourSelmer.Replace FourSelmer.NormGrid
noncomputable section
namespace FourSelmer.Chart
variable {n h : ℕ} {Q P : Finset ℕ} {l k : ℤ} {g : Gate Q l k}
  {y : Part (n+1) h} {D : Data (n+1)} {G : List ℕ → Finset ℕ}
  {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {r : List ℕ}

structure Sources (g : Gate Q l k) (y : Part (n+1) h) where
  Θ : Type
  lab : ℕ → Θ
  S : Finset ℕ
  col : ℕ → ℕ → Column y
  W : ℕ → ℕ → ℂ
  Y : ℕ → ℕ → ℂ
  a : ℕ → ℂ
  b : ℕ → ℂ
  borrowed : ℕ
  const : ∀ q ∈ Q, g.allow q → g.const q = a q * b q
  mult : ∀ p ∈ S, ∀ q ∈ Q, g.live p q →
    Y p (q * borrowed) * b (q * borrowed) =
      (Y p borrowed * b borrowed) * (Y p q * b q)
  fixed : ∀ p ∈ S, ‖Y p borrowed * b borrowed‖ ≤ 1
  bound : ∀ p ∈ S, ∀ q ∈ Q, g.live p q → ‖W p q * Y p q‖ ≤ 1

namespace Sources
variable (s : Sources g y)

def trace : Trace y where
  Θ := s.Θ
  S := s.S
  lab := s.lab
  col := s.col
  fixed p := s.Y p s.borrowed * s.b s.borrowed
  moving := g.mov (fun p q => s.W p q * s.Y p q)

def leftSign (d : Frame (n+1)) (i : Fin (n+1)) (v : Bits (Side (n+1))) :=
  sgn ((first d.B).val (src d.left (L v)) (dst d.left i))
def rightSign (d : Frame (n+1)) (i : Fin (n+1)) (v : Bits (Side (n+1))) :=
  sgn ((second d.B).val (src d.right (R v)) (dst d.right i))

theorem sign {p q : ℕ} {d : Frame (n+1)} (hp : p ∈ s.S) (hq : q ∈ Q)
    (hs : g.live p q)
    (hl : leftSign d i v = s.W p q * s.a q)
    (hr : rightSign d i v = s.Y p (q*s.borrowed) * s.b (q*s.borrowed)) :
    phase d i v = s.trace.fixed p * s.trace.moving p q := by
  change leftSign d i v * rightSign d i v = _
  rw [hl,hr,s.mult p hp q hq hs]
  simp only [trace,Gate.mov,ite_eq_left hs,s.const q hq hs.1]
  ring

theorem compatible
    (hsub : s.S ⊆ P)
    (hcover : ∀ q ∈ Q, ∀ p ∈ P, uses Q G D i v C y r q p → p ∈ s.S)
    (he : ∀ q ∈ Q, ∀ p ∈ s.S, uses Q G D i v C y r q p →
      g.live p q ∧
      leftSign (D (ins C y r q) p) i v = s.W p q * s.a q ∧
      rightSign (D (ins C y r q) p) i v = s.Y p (q*s.borrowed) * s.b (q*s.borrowed))
    (hdet : ∀ q ∈ Q, ∀ p ∈ s.S, ∀ p' ∈ s.S,
      s.lab p = s.lab p' → p%q = p'%q → s.col p q = s.col p' q →
      uses Q G D i v C y r q p → uses Q G D i v C y r q p' ∧ t p = t p' ∧
        agree i (D (ins C y r q) p) (D (ins C y r q) p')) :
    Compatible P Q G D t i v C y r s.trace := by
  refine ⟨hsub,hcover,s.fixed,fun p hp q hq =>
    g.mov_small hq (s.bound p hp q hq),?_,?_⟩
  · intro q hq p hp h
    obtain ⟨a,b,c⟩ := he q hq p hp h
    exact s.sign hp hq a b c
  · intro q hq p hp p' hp' h
    have hah := Prod.mk.inj h
    exact hdet q hq p hp p' hp' hah.1 (Prod.mk.inj hah.2).1 (Prod.mk.inj hah.2).2

#print axioms sign
#print axioms compatible
end Sources
end FourSelmer.Chart

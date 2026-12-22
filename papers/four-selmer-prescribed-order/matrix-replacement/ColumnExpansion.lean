import StepLabels
/-! Walsh inversion of the dependence on f_q. The borrowed target
indicator remains inside the amplitude until this expansion. -/
open Finset FourSelmer.Replace
noncomputable section
open scoped Classical
namespace FourSelmer.Chart
variable {n h : ℕ} {P Q : Finset ℕ} {D : Data (n+1)} {G : List ℕ → Finset ℕ}
  {t : ℕ → ℕ} {i : Fin (n+1)} {v : Bits (Side (n+1))}
  {C : Cut (n+1) h} {y : Part (n+1) h} {r : List ℕ}
  {w : Trace y} {u : Test} {c : ℕ → ℂ}

def twistSign (w : Trace y) (e : Column y) (p q : ℕ) :=
  walsh e (w.col p q) * w.moving p q

def term (w : Trace y) (c : ℕ → ℂ) (e : Column y) (b : ℕ → w.Θ → ℕ → ℂ)
    (q : ℕ) := ∑ p ∈ w.S, (c p * w.fixed p) * (b q (w.lab p) (p%q) * twistSign w e p q)

def partTotal (P : Finset ℕ) (G : List ℕ → Finset ℕ) (D : Data (n+1))
    (t : ℕ → ℕ) (i : Fin (n+1)) (v : Bits (Side (n+1))) (C : Cut (n+1) h)
    (u : Test) (c : ℕ → ℂ) (y : Part (n+1) h) (m : List ℕ) :=
  ∑ p ∈ P, c p * atom G D t i v C y u m p

theorem Compatible.expand (H : Compatible P Q G D t i v C y r w) (hu : bounded u)
    (c : ℕ → ℂ) :
    ∃ b : Column y → ℕ → w.Θ → ℕ → ℂ, (∀ e q θ z, ‖b e q θ z‖ ≤ 1) ∧
      ∀ q ∈ Q, ins C y r q ∈ tuples (n+1) Q →
        partTotal P G D t i v C u c y (ins C y r q) =
        ∑ e : Column y, term w c e (b e) q := by
  obtain ⟨f,hf,he⟩ := H.coeff hu
  let b := fun (e : Column y) q θ z => fourier (fun v => f q (θ,z,v)) e
  refine ⟨b,fun e q θ z => fourier_bound (fun v => hf q (θ,z,v)) _,?_⟩
  intro q hq hm
  unfold term partTotal
  rw [sum_comm,← sum_subset H.sub (f:=fun p => c p * atom G D t i v C y u (ins C y r q) p)
    (by
      intro p hp hn
      have h : ¬hit G D i v C y (ins C y r q) p := fun h => hn (H.cover q hq p hp ⟨hm,h⟩)
      simp [atom,h])]
  refine sum_congr rfl fun p hp => ?_
  have hinv : ∑ e : Column y, b e q (w.lab p) (p%q) * walsh e (w.col p q) =
      amplitudeAt Q G D t i v C y r u q p :=
    (fourier_inverse (fun v => f q (w.lab p,p%q,v)) _).trans (he q hq p hp)
  simp only [twistSign,←mul_sum,←mul_assoc (b _ _ _ _),←sum_mul,hinv]
  by_cases ht : hit G D i v C y (ins C y r q) p
  · have hs : uses Q G D i v C y r q p := ⟨hm,ht⟩
    rw [atom,ite_eq_left ht,amplitudeAt,ite_eq_left hs,H.sign q hq p hp hs]
    ring
  · have hs : ¬uses Q G D i v C y r q p := fun h => ht h.2
    simp [atom,amplitudeAt,hs,ht]

/-- For each column character, an arithmetic certificate represents
the term on all relevant primes except the denominator set. -/
def Extends (Q : Finset ℕ) (h : ℕ) (X Y : ℝ) {y : Part (n+1) h} (w : Trace y) :=
  ∀ e : Column y, ∀ b : ℕ → w.Θ → ℕ → ℂ, (∀ q θ z, ‖b q θ z‖ ≤ 1) →
    ∀ c : ℕ → ℂ, (∀ p ∈ w.S, ‖c p‖ ≤ 1) →
    ∃ z : Cell, z.Valid Q h X Y ∧ ∀ q ∈ Q,
      ‖∑ p ∈ w.S, c p * (b q (w.lab p) (p%q) * twistSign w e p q)‖ ≤ z.cost q

theorem piece_cells {X Y : ℝ} (H : Compatible P Q G D t i v C y r w)
    (hex : Extends Q h X Y w) (hu : bounded u) (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) :
    ∃ f : Column y → Cell, (∀ e, (f e).Valid Q h X Y) ∧
      ∀ q ∈ Q, ins C y r q ∈ tuples (n+1) Q →
        ‖partTotal P G D t i v C u c y (ins C y r q)‖ ≤ ∑ e, (f e).cost q := by
  obtain ⟨b,hb,hq⟩ := H.expand hu c
  have hbound (p) (hp : p ∈ w.S) : ‖c p * w.fixed p‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (H.fixed_le p hp)).trans (hc p (H.sub hp))
  choose f hf hcost using fun e => hex e (b e) (hb e) _ hbound
  refine ⟨f,hf,fun q hv hm => ?_⟩
  rw [hq q hv hm]
  exact (norm_sum_le _ _).trans (sum_le_sum fun e _ => hcost e q hv)

#print axioms Compatible.expand
#print axioms piece_cells
end FourSelmer.Chart

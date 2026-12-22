import ConicFibers
import NormWords

/-! With one source the integer-set estimate is unconditional once the
box sizes and unit conditions are in range. -/
open Finset Real Filter FourSelmer.Replace FourSelmer.Conic
namespace FourSelmer.NormGrid
noncomputable section
variable {X C κ : ℝ} {Q : Finset ℕ} {h k : ℕ}

structure Scale (X : ℝ) (h : ℕ) (Q : Finset ℕ) : Prop where
  large : 1 ≤ X
  height : (h:ℝ)^2 ≤ log X / 1000000
  pool : Pool ⌊cutoff h⌋₊ Q

lemma scale_of_window {M : ℕ} {U : Finset (ZMod M)} (hu : Allowed U)
    (hk : 0 < κ) (hκ : κ ≤ (10:ℝ)^(-6:ℤ)) :
    ∀ᶠ X : ℝ in atTop, Scale X (height κ X) (window U (height κ X)) := by
  filter_upwards [eventually_ge_atTop 1,(height_tends hk).eventually (eventually_ge_atTop 1)]
    with X hx hh
  refine ⟨hx,(height_bounds hk hx hh).1.trans ?_,hu.pool _⟩
  norm_num at hκ
  linarith [mul_le_mul_of_nonneg_right hκ (log_nonneg hx)]

namespace Box
structure Valid (D : Box) (X : ℝ) (h : ℕ) (C : ℝ) : Prop where
  odd : Odd D.m
  sqfree : Squarefree D.m
  unitA : IsUnit (D.A : ZMod D.m)
  unitb : IsUnit (D.b : ZMod D.m)
  small : (D.m : ℝ) ≤ C*√X
  few : (D.m.primeFactors.card : ℝ) ≤ √(h:ℝ)
  wide : √X ≤ C*D.H
  high : √X ≤ C*D.J

def Law (X : ℝ) (h : ℕ) (C : ℝ) : Prop :=
  ∀ D : Box, D.Valid X h C →
    (∑ _x ∈ D.T, (1:ℝ)) ≤ D.area * (2 * exp (√(h:ℝ))) ∧
    ∀ R : ℕ, ∀ [NeZero R], (R:ℝ) ≤ X^(1/625:ℝ) → R.Coprime D.m →
      ∑ u, |fiberMass D.T (fun _ => 1) (D.π R) u - (D.model R).re| ≤
        D.area * X^(-(1/5):ℝ)

theorem law {κ : ℝ} (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hc : 0 < C) :
    ∀ᶠ X : ℝ in atTop, Law X (height κ X) C := by
  filter_upwards [rectangle_lemma hk hu C hc,box_uniform hk hu C hc,
    eventually_ge_atTop 1] with X hr he hx
  intro D V
  constructor
  · have h1 : ((1:ℕ):ℝ) ≤ X^(1/625:ℝ) := by
      rw [Nat.cast_one]; exact Real.one_le_rpow hx (by norm_num)
    have H := (hr D.m 1 D.H D.J V.odd V.sqfree V.small V.few (Nat.coprime_one_left _)
      h1 V.wide V.high D.A D.b D.a D.c V.unitA V.unitb).2
    rw [← count D (R:=1) (fun _ => 1)] at H
    simpa only [sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast,area,height] using H
  · intro R _ hR hco
    exact (fibers V.odd V.sqfree V.unitA V.unitb hco).trans
      (he D.m R D.H D.J V.sqfree V.small V.few hR V.wide V.high)

structure Symbols (D : Box) (Q : Finset ℕ) (χ : ℕ → ℕ × ℕ → ℂ)
    (address : ℕ → ℕ × ℕ → ℕ) : Prop where
  at_prime : ∀ q ∈ Q, (∀ u ∈ D.T, χ q u = 0) ∨
    (q.Coprime D.m ∧ ∃ d : Stamp Unit D.A q, ∀ u ∈ D.T,
      address q u = d.read (N D.A (D.π q u)) () ∧ χ q u = d.sign (D.π q u) ())

variable {D : Box} {χ : ℕ → ℕ × ℕ → ℂ} {address : ℕ → ℕ × ℕ → ℕ}

lemma Symbols.small (H : D.Symbols Q χ address) {q : ℕ} (hq : q ∈ Q)
    {x : ℕ × ℕ} (hx : x ∈ D.T) : ‖χ q x‖ ≤ 1 := by
  rcases H.at_prime q hq with H|⟨_,d,H⟩
  · simp [H x hx]
  · rw [(H x hx).2]; exact d.le _ _

theorem words (L : Law X h C) (V : D.Valid X h C) (S : Scale X h Q)
    (H : D.Symbols Q χ address) (hk : k = 10*h)
    (B : ℕ → ℕ → ℂ) (hB : ∀ q a, ‖B q a‖ ≤ 1)
    (s : Slot k → Q) (hs : hasSingleton s) :
    (∀ u ∈ D.T, ∃ j, χ (s j).val u = 0) ∨
      residueModel s D.T (fun _ => 1) (fun q u => B q.val (address q.val u) * χ q.val u)
        (D.area * X^(-(1/5):ℝ)) := by
  classical
  by_cases hz : ∃ i, ∀ u ∈ D.T, χ (s i).val u = 0
  · obtain ⟨i,hi⟩ := hz
    exact Or.inl fun u hu => ⟨i,hi u hu⟩
  right
  have all (q : ℕ) (hq : q ∈ letters s) :=
    (H.at_prime q (sub s hq)).resolve_left (by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hq
      exact fun he => hz ⟨i,he⟩)
  have hr : (prodQ s).Coprime D.m :=
    Nat.coprime_prod_left_iff.mpr fun q hq => (all q hq).1
  have hl : (prodQ s:ℝ) ≤ X^(1/625:ℝ) := by
    have hkc : (k:ℝ) ≤ 10*h := by rw [hk]; push_cast; exact le_rfl
    exact (prod_rpow S.pool s S.large S.height hkc (by norm_num)).trans_eq (by norm_num)
  let _ : NeZero (prodQ s) := ⟨(S.pool.restrict (sub s)).pos.ne'⟩
  have he := (L D V).2 (prodQ s) hl hr
  choose d hd using fun q hq => (all q hq).2
  let E : Plane (prodQ s) ≃ Plane (prodQ s) × Unit := (Equiv.prodPUnit _).symm
  have red (q : ℕ) (hq : q ∈ letters s) (x : ℕ × ℕ) :
      reduce q (E (D.π (prodQ s) x)).1 = D.π q x :=
    reduce_plane (dvd_prod_of_mem (fun i => i) hq) (D.coord x)
  refine norm_words (A:=D.A) (χ:=χ) (address:=address) S.pool hs hB (D.π (prodQ s))
    E d ?_ ?_ (fun _ _ _ _ => rfl) he
  · intro q hq x hx
    rw [red q hq]; exact (hd q hq x hx).1
  · intro q hq x hx
    rw [red q hq]; exact (hd q hq x hx).2

#print axioms law
#print axioms words
end Box
end
end FourSelmer.NormGrid

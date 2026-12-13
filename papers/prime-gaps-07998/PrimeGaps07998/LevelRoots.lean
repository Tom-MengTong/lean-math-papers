import PrimeGaps07998.Sublevel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ComputeDegree

/-!
# At most eighteen cuts on a good lattice line

In the exceptional case of an identically zero level polynomial, a
point of that level would have zero derivative. This is excluded by
transversality before using the finite root bound.
-/
noncomputable section
namespace PrimeGaps.Lines
open Polynomial Filter
open scoped Topology

def Aff.linear (u : Aff) : ℝ[X] := C u.offset + C u.step * X

@[simp] theorem Aff.linear_eval (u : Aff) (x : ℝ) : Polynomial.eval x u.linear = u.eval x := by
  simp [linear, Aff.eval]

namespace Line

def level (s : Line) (T h : ℝ) : ℝ[X] :=
  let a := Polynomial.C (T*s.m.step) * s.m'.linear * s.d.linear
  let b := Polynomial.C (T*s.m'.step) * s.m.linear * s.d.linear
  let v := Polynomial.C (T*s.d.step) * s.m.linear * s.m'.linear
  let u := s.m.linear * s.m'.linear * s.d.linear
  (v-a-b)^3 + Polynomial.C 6 * (v-a-b) * (a^2+b^2-v^2) +
      Polynomial.C 8 * (v^3-a^3-b^3) - Polynomial.C (8*h) * u^3

set_option maxHeartbeats 1200000 in
theorem degree (s : Line) (T h : ℝ) : (s.level T h).natDegree ≤ 9 := by
  simp only [level, Aff.linear]
  compute_degree!

variable {s : Line} {T h x R c ℓ : ℝ}

private theorem clear (a b v u h : ℝ) :
    (v*u-a*u-b*u)^3 + 6 * (v*u-a*u-b*u) * ((a*u)^2+(b*u)^2-(v*u)^2) +
      8 * ((v*u)^3-(a*u)^3-(b*u)^3) - 8*h*u^3 = 8 * u^3 * (P a b v-h) := by
  unfold P p1 q1 r1
  ring

theorem regularAt.level_eval (hs : s.regularAt x) (T h : ℝ) :
    eval x (s.level T h) =
      8 * (s.m.eval x * s.m'.eval x * s.d.eval x)^3 * (s.coeff T x-h) := by
  obtain ⟨hm,hn,hd⟩ := hs
  let u := s.m.eval x * s.m'.eval x * s.d.eval x
  have ha : T*s.m.step * s.m'.eval x * s.d.eval x = s.m.rate T x * u := by
    unfold u Aff.rate
    field_simp
  have hb : T*s.m'.step * s.m.eval x * s.d.eval x = s.m'.rate T x * u := by
    unfold u Aff.rate
    field_simp
  have hv : T*s.d.step * s.m.eval x * s.m'.eval x = s.d.rate T x * u := by
    unfold u Aff.rate
    field_simp
  simp only [level,eval_sub,eval_add,eval_pow,eval_mul,eval_C,Aff.linear_eval,ha,hb,hv]
  exact clear _ _ _ _ _

theorem regularAt.root_iff (hs : s.regularAt x) : (s.level T h).IsRoot x ↔ s.coeff T x = h := by
  have hm := hs.1
  have hn := hs.2.1
  have hd := hs.2.2
  rw [IsRoot.def,hs.level_eval,mul_eq_zero, or_iff_right (by positivity),sub_eq_zero]

theorem Good.nonzero (hg : s.Good T R c x) (ht : 0 < T) (hc₀ : 0 < c) (hc : Transverse R c)
    (hl : |h| ≤ c) : s.level T h ≠ 0 := by
  intro hz
  have he : s.coeff T =ᶠ[𝓝 x] (fun _ => h) := by
    refine hg.1.near.mono fun y hy => hy.root_iff.mp ?_
    rw [hz,IsRoot.def,eval_zero]
  have hs := hg.slope ht hc (he.eq_of_nhds.symm ▸ hl)
  rw [he.deriv_eq,deriv_const,abs_zero,zero_mul] at hs
  exact hc₀.not_ge hs

open scoped Classical in
def cuts (s : Line) (T ℓ : ℝ) : Finset ℝ :=
  (s.level T ℓ).roots.toFinset ∪ (s.level T (-ℓ)).roots.toFinset

theorem cuts_card (s : Line) (T ℓ : ℝ) : (s.cuts T ℓ).card ≤ 18 := by
  classical
  have h (j : ℝ) := (s.level T j).roots.toFinset_card_le.trans
    ((s.level T j).card_roots'.trans (s.degree T j))
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (h ℓ) (h (-ℓ)))

theorem Good.at_cut (hg : s.Good T R c x) (ht : 0 < T) (hc₀ : 0 < c) (hc : Transverse R c)
    (hl : ℓ ≤ c) (he : |s.coeff T x| = ℓ) : x ∈ s.cuts T ℓ := by
  classical
  have hm := hg.nonzero (h := s.coeff T x) ht hc₀ hc (he.le.trans hl)
  have hroot : x ∈ (s.level T (s.coeff T x)).roots :=
    (mem_roots hm).mpr (hg.1.root_iff.mpr rfl)
  unfold cuts
  rw [Finset.mem_union,Multiset.mem_toFinset,Multiset.mem_toFinset]
  rcases le_total 0 (s.coeff T x) with h|h
  · rw [abs_of_nonneg h] at he
    exact Or.inl (he ▸ hroot)
  · rw [abs_of_nonpos h] at he
    have he' : s.coeff T x = -ℓ := by linarith
    exact Or.inr (he' ▸ hroot)

end Line
end PrimeGaps.Lines

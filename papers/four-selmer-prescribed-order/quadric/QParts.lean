import QSquare
/-! Split l=t²s, s squarefree. Retain the primes of s absent from
both t and the bad integer, put the rest in a divisor of t·bad. This
uses the prime estimate only at primes exactly dividing l. -/
open Finset Real RML.ExpSum.Weil FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {m b : ℕ}
structure Pieces (m b : ℕ) where
  t : ℕ
  d : ℕ
  g : ℕ
  mul : g*(t^2*d) = m
  good : Squarefree g
  sf_d : Squarefree d
  cop : g.Coprime (t^2*d)
  avoid : g.Coprime b
  dvd : d ∣ t*b

theorem has_pieces (hm : 0 < m) (b : ℕ) : Nonempty (Pieces m b) := by
  obtain ⟨t,s,hmul,hs⟩ := exists_sq_mul_squarefree m
  have hs' : 0 < s := Nat.pos_of_mul_pos_left (hmul.symm ▸ hm : 0 < t^2*s)
  let d := s.gcd (t*b)
  let g := s / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hs'
  have hgd : g*d = s := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hcop : g.Coprime d ∧ Squarefree g ∧ Squarefree d :=
    Nat.squarefree_mul_iff.mp (by rw [hgd]; exact hs)
  have hh : g.Coprime (t*b) := by
    have h₁ : g.Coprime (t*b/d) := Nat.coprime_div_gcd_div_gcd hd
    have h₂ := h₁.mul_right hcop.1
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at h₂
  obtain ⟨ht,hb⟩ := Nat.coprime_mul_iff_right.mp hh
  exact ⟨⟨t,d,g,by rw [←hmul,←hgd]; ring,hcop.2.1,hcop.2.2,(ht.pow_right 2).mul_right hcop.1,
    hb,Nat.gcd_dvd_right _ _⟩⟩

def parts (m b : ℕ) [NeZero m] : Pieces m b := Classical.choice (has_pieces (NeZero.pos _) b)
variable [NeZero m]
lemma Pieces.g_pos (p : Pieces m b) : 0 < p.g :=
  Nat.pos_of_mul_pos_right (p.mul.symm ▸ NeZero.pos m : 0 < p.g * (p.t^2*p.d))
lemma Pieces.res_pos (p : Pieces m b) : 0 < p.t^2*p.d :=
  Nat.pos_of_mul_pos_left (p.mul.symm ▸ NeZero.pos m : 0 < p.g * (p.t^2*p.d))
lemma Pieces.d_pos (p : Pieces m b) : 0 < p.d := Nat.pos_of_mul_pos_left p.res_pos
lemma Pieces.t_pos (p : Pieces m b) : 0 < p.t := Nat.pos_of_ne_zero fun he =>
  p.res_pos.ne' (by rw [he]; simp)

def rate (m b : ℕ) [NeZero m] : ℝ :=
  let g := (parts m b).g
  (g.divisors.card:ℝ) / √g
lemma rate_nn (m b : ℕ) [NeZero m] : 0 ≤ rate m b := by unfold rate; positivity

private lemma combined {g k : ℕ} [NeZero g] [NeZero k] [NeZero (g*k)]
    {G : Rect} (h : G.Size) (hs : Squarefree g) (hc : g.Coprime k)
    (ha : g.Coprime G.bad) {r : ZMod (g*k)} (hr : IsUnit r) (c : Pt) (u : ℤ) :
    ‖bulk r G c u‖ ≤ 4 * (G.D:ℝ)^2 * ((g*k:ℕ):ℝ)^3 * (g.divisors.card / √g) := by
  have h₁ := square_bound hs ha (crt_local_left_isUnit hc hr) c u
  have h₂ := crude (crt_local_right_isUnit hc hr) h c u
  rw [bulk_crt hc,norm_mul]
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  have hg : (0:ℝ) < g := by exact_mod_cast NeZero.pos _
  rw [Nat.cast_mul,←mul_div_assoc,eq_div_iff (Real.sqrt_pos.2 hg).ne']
  linear_combination
    4*(G.D:ℝ)^2*(g:ℝ)^2*(k:ℝ)^3*(g.divisors.card:ℝ) * (Real.mul_self_sqrt hg.le)

theorem all_moduli {G : Rect} (h : G.Size) {r : ZMod m} (hr : IsUnit r)
    (c : Pt) (u : ℤ) :
    ‖bulk r G c u‖ ≤ 4 * (G.D:ℝ)^2 * (m:ℝ)^3 * rate m G.bad := by
  let p := parts m G.bad
  have : NeZero p.g := ⟨p.g_pos.ne'⟩
  have : NeZero (p.t^2*p.d) := ⟨p.res_pos.ne'⟩
  suffices ∀ n : ℕ, ∀ [NeZero n], p.g*(p.t^2*p.d) = n → ∀ s : ZMod n, IsUnit s →
      ‖bulk s G c u‖ ≤ 4 * (G.D:ℝ)^2 * (n:ℝ)^3 * (p.g.divisors.card / √p.g) from
    this m p.mul r hr
  intro n _ he
  subst n
  intro s hs
  exact combined h p.good p.cop p.avoid hs _ _

#print axioms all_moduli
end
end FourSelmer.Arc.Residue

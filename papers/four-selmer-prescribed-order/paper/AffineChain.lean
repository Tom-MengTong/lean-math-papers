import AffineIterate

/-! An arbitrary finite sequence of coprime odd prime factors.
The slope and offset may be chosen separately at each factor.
A test on the number of positive signs sees at most 5n/Q error. -/
namespace FourSelmer.Signs
noncomputable section

inductive Chain (Q : ℝ) : (d n : ℕ) → (ZMod d → ℕ) → Prop where
  | nil : Chain Q 1 0 (fun _ => 0)
  | cons {d n q : ℕ} [Fact q.Prime] {l k : ZMod q} {z : ZMod d → ℕ}
      (hc : q.Coprime d) (ho : q ≠ 2) (hl : l ≠ 0) (hk : k ≠ 0) (hQ : Q ≤ q)
      (old : Chain Q d n z) : Chain Q (q*d) (n+1) (extend hc l k z)

theorem Chain.compare {Q : ℝ} (hp : 0 < Q) {d n : ℕ} {z : ZMod d → ℕ}
    (H : Chain Q d n z) :
    0 < d ∧ ∀ [NeZero d], Approximates d n z (5*n/Q) := by
  induction H with
  | nil =>
    refine ⟨by decide,?_⟩
    intro _
    simpa only [Nat.cast_zero,mul_zero,zero_div] using empty
  | @cons d n q inst l k z hc ho hl hk hQ old ih =>
    have : NeZero d := ⟨ih.1.ne'⟩
    have hq := (Fact.out : Nat.Prime q).pos
    refine ⟨Nat.mul_pos hq ih.1,?_⟩
    intro _ f hf
    refine (propagate hc ho hl hk ih.2 f hf).trans ?_
    have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5) hp hQ
    push_cast
    exact (add_le_add_left hx _).trans_eq (by ring)

#print axioms Chain.compare
end
end FourSelmer.Signs

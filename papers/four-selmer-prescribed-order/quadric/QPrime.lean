import QGood
/-! A good prime contributes a Kloosterman sum with nonzero linear
coefficient. In particular no assumption on the inverse twist is used. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Residue
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G : Rect}

theorem prime_bound (hc : p.Coprime G.bad) {r : ZMod p} (hr : IsUnit r)
    (c : Pt) (u : ℤ) :
    ‖bulk r G c u‖ ≤ (p.divisors.card:ℝ) * (p:ℝ)^2 * √p := by
  have hp : p.Prime := Fact.out
  have hn : ((2*G.b*(co G).1.1*(co G).1.2*(co G).2.1*(co G).2.2 : ℤ):ZMod p) ≠ 0 := by
    intro he
    apply hp.coprime_iff_not_dvd.mp hc
    simpa only [co,Rect.bad,neg_mul] using
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  simp only [Int.cast_mul,Int.cast_ofNat,ne_eq,mul_eq_zero,not_or] at hn
  obtain ⟨⟨⟨⟨⟨h₂,hb⟩,h₁⟩,h₂'⟩,h₃⟩,h₄⟩ := hn
  have he : p ≠ 2 := by
    intro h
    apply h₂
    exact (by norm_cast : (2:ZMod p)=↑(2:ℕ)).trans
      ((congrArg (fun z : ℕ => (z:ZMod p)) h.symm).trans (ZMod.natCast_self p))
  obtain ⟨x,A,hA,ha⟩ := good_pair (h:=(co G).1) he h₂ hr.ne_zero h₁ h₂' c.1
  obtain ⟨y,B,hB,hb'⟩ := good_pair (h:=(co G).2) he h₂ hr.ne_zero h₃ h₄ c.2
  let U := -(r*(G.b:ZMod p))
  let V := r*(u:ZMod p)+x+y
  have heq : bulk r G c u = unitSum U V * (A*B) := by
    rw [bulk,unitSum,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [entry,fourGauss,ha,hb',phase]
    have he' : U * (a:ZMod p)+V * (↑a⁻¹:ZMod p) =
        r * (-(G.b:ZMod p)*(a:ZMod p)+(u:ZMod p)*(↑a⁻¹:ZMod p)) +
          x*(↑a⁻¹:ZMod p)+y*(↑a⁻¹:ZMod p) := by unfold U V; ring
    rw [he',AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
    ring
  have hu : IsUnit U := (hr.mul (isUnit_iff_ne_zero.mpr hb)).neg
  rw [heq,norm_mul,norm_mul]
  apply (mul_le_mul (odd_kloosterman p (hp.odd_of_ne_two he) U V hu)
    (mul_le_mul hA hB (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

#print axioms prime_bound
end
end FourSelmer.Arc.Residue

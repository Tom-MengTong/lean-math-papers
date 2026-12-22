import MixedRamBase
/-! The variable root can be oriented to match a fixed residue choice
for the ratio P/S. This argument also handles negative slopes. -/
namespace FourSelmer.Place
noncomputable section
variable {a : ℕ} [Fact a.Prime] {j k : ℤ} {g e : Point a}

lemma quotient_orientation (h2 : a ≠ 2) (hz : BaseAt e (zPick e))
    (hg : ‖(g.N:ℚ_[a])/a‖ = 1) (h : g.N*(k:ℚ) = e.N*(j:ℚ)) (hk : (k:ZMod a) ≠ 0) :
    ∃ x : ℤ_[a], (g.N:ℚ_[a]) = -(a:ℚ_[a]) * (x:ℚ_[a])^2 ∧
      PadicInt.toZMod x = PadicInt.toZMod (zPick e) * rootPick ((j:ZMod a) / (k:ZMod a)) := by
  obtain ⟨w,hw,he⟩ := ram_ratio g h2 (Fact.out : a.Prime).squarefree (dvd_refl _) hg
  obtain ⟨x,rfl⟩ := integral hw.le
  have hf := congrArg (fun r : ℚ => (r:ℚ_[a])) h
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast] at hf
  rw [he,hz.eqn,mul_assoc,mul_assoc] at hf
  have ha : (a:ℚ_[a]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : a.Prime).ne_zero
  have hb : x^2*(k:ℤ_[a]) = zPick e ^ 2*(j:ℤ_[a]) :=
    Subtype.ext (mul_left_cancel₀ (neg_ne_zero.mpr ha) hf)
  have hr := congrArg (PadicInt.toZMod (p:=a)) hb
  rw [map_mul,map_mul,map_pow,map_pow,map_intCast,map_intCast] at hr
  rw [←eq_div_iff hk, mul_div_assoc] at hr
  obtain ⟨v,hv,ht⟩ := orient (unit_red hz.unit) hr
  exact ⟨v,by rwa [hv],ht⟩

#print axioms quotient_orientation
end
end FourSelmer.Place

import MixedRamSign
import MixedRamRoots
/-! The factor at an overlapping prime is the product of two
characters, one fixed and one on the single affine coordinate. -/
open FourSelmer.NormGrid
namespace FourSelmer.Place
noncomputable section
variable {a B : ℕ} [Fact a.Prime] {j k : ℤ} {g e : Point a} {R : ℚ}

lemma root_ne_one {r : ZMod a} (h : r ≠ 1) : rootPick r ≠ 1 := by
  rw [rootPick]
  split
  · next hh =>
    intro he
    have hv := hh.choose_spec
    rw [he,one_pow] at hv
    exact h hv.symm
  · exact zero_ne_one

def diagonal (e : Point a) (r : ZMod a) :=
  chi a (PadicInt.toZMod (zPick e)) * chi a (rootPick r - 1)

theorem MSite.ram (h8 : a%8 = 1)
    (he : ‖(e.N:ℚ_[a])/a‖ = 1) (hg : ‖(g.N:ℚ_[a])/a‖ = 1)
    (hR : e.N - g.N = R) (h : g.N*(k:ℚ) = e.N*(j:ℚ)) (hk : (k:ZMod a) ≠ 0)
    (hne : (j:ZMod a) / (k:ZMod a) ≠ 1)
    (hb : B ≠ 0) (hd : a ∣ B) (hs : IsSquare ((B/a:ℕ):ℚ_[a])) :
    ∃ s : MSite e R a, s.symbol B = diagonal e ((j:ZMod a) / (k:ZMod a)) := by
  have h2 : a ≠ 2 := by omega
  have hz := base_at e h2 he
  obtain ⟨x,hx,hr⟩ := quotient_orientation h2 hz hg h hk
  have hu : PadicInt.toZMod (x - zPick e) =
      PadicInt.toZMod (zPick e) * (rootPick ((j:ZMod a) / (k:ZMod a)) - 1) := by
    rw [map_sub,hr,mul_sub,mul_one]
  have hn : PadicInt.toZMod (x-zPick e) ≠ 0 := by
    rw [hu]; exact mul_ne_zero (unit_red hz.unit) (sub_ne_zero.mpr (root_ne_one hne))
  refine ⟨⟨x,0,zPick e,1,?_,?_,hz.nz,?_⟩,?_⟩
  · rw [hz.eqn]; ring
  · rw [←hR,Rat.cast_sub,hz.eqn,hx]; ring
  · rw [←PadicInt.coe_sub]; exact lift_nz hn
  · have hb' : (B:ℚ_[a]) ≠ 0 := Nat.cast_ne_zero.mpr hb
    change H a (e.tangent 0 (zPick e) 1) B * H a ((x:ℚ_[a])-zPick e) B = _
    rw [hz.reduce _ hb',←PadicInt.coe_sub,H_overlap h8 _ hn hb hd hs,hu,chi_prod]
    rfl

#print axioms MSite.ram
end
end FourSelmer.Place

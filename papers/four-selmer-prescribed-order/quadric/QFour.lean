import QPrefix
/-! The sharp transform in four coordinates, with an explicit bound for
all nonzero frequencies together. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc
noncomputable section
open scoped Classical

def co (G : Rect) : Four ℤ := ((G.c,-G.A),(G.d,-G.B))

variable {P D l R : ℕ} [NeZero l] [NeZero R] {β : ℝ} {a : ℤ} {G : Rect}

def ground (v : Vec4 R) (c : Vec4 l) :=
  (freq v.1.1 c.1.1 = 0 ∧ freq v.1.2 c.1.2 = 0) ∧
  (freq v.2.1 c.2.1 = 0 ∧ freq v.2.2 c.2.2 = 0)

def arch (G : Rect) (β : ℝ) (v : Vec4 R) (c : Vec4 l) :=
  (cutWave G.P G.cuts.1.1 (co G).1.1 β (freq v.1.1 c.1.1) * cutWave G.P G.cuts.1.2 (co G).1.2 β (freq v.1.2 c.1.2)) *
  (cutWave G.P G.cuts.2.1 (co G).2.1 β (freq v.2.1 c.2.1) * cutWave G.P G.cuts.2.2 (co G).2.2 β (freq v.2.2 c.2.2))

theorem Band.one_wave {n : ℕ} (hn : n ≤ 4*P+1) (g : Band P D l β) (ha : coeff a D) (v : ZMod R) :
    Budget (fun c : ZMod l => cutWave P n a β (freq v c)) (fun c => freq v c = 0)
      (factor P D β) (gain P R l β) := by
  refine ⟨g.total_cut ha v hn,?_⟩
  have h := g.nonzero_cut ha v hn
  rw [offZ,sum_filter] at h
  simpa only [ne_eq,ite_not] using h

theorem four (h : G.Size) (g : Band G.P G.D l β) (v : Vec4 R) :
    Budget (arch G β v : Vec4 l → ℂ) (ground v)
      (factor G.P G.D β ^ 4) (4 * gain G.P R l β) := by
  have a : coeff (co G).1.2 G.D := by simpa [coeff,co] using h.a
  have b : coeff (co G).2.2 G.D := by simpa [coeff,co] using h.b
  rw [show factor G.P G.D β ^ 4 = (factor G.P G.D β*factor G.P G.D β) *
    (factor G.P G.D β*factor G.P G.D β) by ring,
    show 4*gain G.P R l β = (gain G.P R l β+gain G.P R l β) +
      (gain G.P R l β+gain G.P R l β) by ring]
  exact ((g.one_wave h.sides.1.1 (a:=G.c) h.c v.1.1).pair (g.one_wave h.sides.1.2 a v.1.2)).pair
    ((g.one_wave h.sides.2.1 (a:=G.d) h.d v.2.1).pair (g.one_wave h.sides.2.2 b v.2.2))

#print axioms four
end
end FourSelmer.Arc

import QUniform

/-! Specialize rectangular discrepancy to the positive majorant
used for the two norm equations. -/
open Finset Real FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Arc.Expand
noncomputable section
variable {R : ℕ}

def ofNorm (G : Quad) : Rect :=
  ⟨⟨G.c,G.A*G.c,G.d,G.B*G.d,G.b,G.P,G.D⟩,full G.P⟩

lemma norm_size {G : Quad} (h : G.Size) : (ofNorm G).Size :=
  ⟨h.big,h.fit,h.c,h.d,h.a,h.b,h.rhs,by simp [ofNorm,Fits,full]⟩

lemma norm_box (G : Quad) : (ofNorm G).T = G.T := by
  have hc : (ofNorm G).cube = Quad.cube G.P := full_box (ofNorm G).toForm
  have he : (ofNorm G).value = G.value := by
    funext x
    simp only [ofNorm,Rect.value,Quad.value,normZ]
    ring
  rw [Rect.T,hc,he]
  rfl

lemma norm_good {G : Quad} {s : Vec4 R} (h : G.good s) : (ofNorm G).good s := by
  simp only [ofNorm,Rect.good,Int.cast_mul]
  unfold Quad.good N at h
  rw [←h];ring

def mass (G : Quad) (s : Vec4 R) := fiberMass G.T (fun _ => 1) (Quad.resid R) s
def scale (G : Quad) (R : ℕ) :=
  (G.D:ℝ)^6 * R * (G.P:ℝ) ^ (151/100:ℝ)

theorem uniform : ∃ K : ℝ, 0 < K ∧ ∀ G : Quad, G.Size → ∀ R : ℕ, ∀ [NeZero R],
    G.reg R → ∀ s t : Vec4 R, G.good s → G.good t →
      |mass G s - mass G t| ≤ K * scale G R := by
  obtain ⟨K,hK,b⟩ := rectangles (show 0 < (1:ℝ)/100 by norm_num)
  refine ⟨K,hK,fun G h R _ hr s t hs ht => ?_⟩
  have hd : (ofNorm G).reg R := by
    simpa only [ofNorm,Rect.reg,Rect.bad,Quad.reg,Quad.bad,neg_mul] using hr
  have v := b _ (norm_size h) R hd s t (norm_good hs) (norm_good ht)
  rw [rectMass,rectMass,norm_box,rectScale,show 3/2+(1:ℝ)/100 = 151/100 by norm_num] at v
  exact v

#print axioms uniform
end
end FourSelmer.Arc.Expand

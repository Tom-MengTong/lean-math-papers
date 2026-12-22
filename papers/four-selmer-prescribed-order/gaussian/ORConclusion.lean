import ORNormalize

/-! Conditioning at pure rank 2m gives the even alternating law, with a
quantitative estimate valid for every event in the kernel dimension. -/
open Finset Real Filter FourSelmer.Flip FourSelmer.Signs FourSelmer.Sample FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.GivenRank

variable {I B : Type} [Fintype I] [Fintype B] {a : I → ℝ} {x : I → Row}
  {b : B → ℝ} {t : B → ℕ} {h m : ℕ} {A ξ : ℝ}

structure Law (A : ℝ) (h m : ℕ) (a : I → ℝ) (x : I → Row) : Prop where
  positive : 0 < joint (2*m) a x Set.univ
  main : |joint (2*m) a x Set.univ-density h (2*m)| ≤ constant A*rate h*density h (2*m)
  conditional : ∀ U, |joint (2*m) a x U / joint (2*m) a x Set.univ-kernel (2*m) U| ≤ 12/h
  elementary : |joint (2*m) a x {0} / joint (2*m) a x Set.univ-rho| ≤ 14/h

theorem rank_short (H : Interior A h) (G : Setup A h) (hx : centralOrder A h m)
    (T : Short h b t) (hn : Near h a x b t ξ) (he : ξ ≤ 3*saving h (goal A)) :
    Law A h m a x := by
  have a1 := (rank_transfer H hx T hn Set.univ).trans he
  rw [full,mul_one] at a1
  have a2 := order_mass H.toLarge hx a1 (anchor_main H hx T)
  have z := density_pos H.pos (2*m)
  have a3 := mul_le_mul_of_nonneg_right G.small z.le
  have l : density h (2*m) ≤ 2*joint (2*m) a x Set.univ := by
    linarith only [a3,(abs_le.mp a2).1]
  have p : 0 < joint (2*m) a x Set.univ := by linarith only [l,z]
  have e := fun U => GivenRank.normalized p H.pos (bounds _ U)
    a1 ((rank_transfer H hx T hn U).trans he) (rel H.toLarge hx) l
  refine ⟨p,a2,e,?_⟩
  have w : h ≤ 2*m := by have := (H.range hx).2;omega
  refine ((abs_sub_le _ _ _).trans (add_le_add (e {0}) (at_zero G w (by omega)))).trans ?_
  have h0 := H.hp
  field_simp
  norm_num

theorem rank_condition (H : Accurate A h) (G : Setup A h) (hx : centralOrder A h m)
    (hb : ∀ i, 0 ≤ b i) (hs : ∑ i, b i = 1) (ht : ∀ i, 1 ≤ t i)
    (hn : Near h a x b t (saving h (goal A))) (he : tailMass h b t ≤ saving h (goal A)) :
    Law A h m a x :=
  rank_short H.toInterior G hx (clip_short H.toLarge hb hs ht) (near_clip hb hn) (by linarith)

#print axioms rank_condition
end FourSelmer.GivenRank

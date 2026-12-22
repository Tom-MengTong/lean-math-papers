import VectorPrimes

/-! Matrix evaluations with no labels or Walsh tests. W uses a single
target out of its source. Y may overlap. The mixed entry is oriented
W first, as in the local calculation of the manuscript. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
namespace FourSelmer.Pick
noncomputable section
variable {n t U p h : ℕ} {m : List ℕ} {d : Frame (n+1)} {a : ReadingTable} {c : CrossTable}

structure ProductsAt (a : ReadingTable) (c : CrossTable) (h t p U : ℕ)
    (m : List ℕ) (d : Frame (n+1)) : Prop where
  W : ∀ (x : Bits (Fin d.a)) (i : Fin d.a), x ≠ 0 → x i = 0 →
    sgn (d.B.val (x,0) (Pi.basisFun Bit _ i,0)) =
      a.W h (wSupport t U m d.left x) p (point t U m (d.left i))
  Y : ∀ (x : Bits (Fin d.b)) (j : Fin d.b), x ≠ 0 → x j = 0 →
    sgn (d.B.val (0,x) (0,Pi.basisFun Bit _ j)) =
      ∏ b ∈ ySupport t U m d.right (Pi.basisFun Bit _ j),
        a.Y h (ySupport t U m d.right x) U b
  WY : ∀ (i : Fin d.a) (j : Fin d.b),
    d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j) =
      c m (point t U m (d.left i)) (ySupport t U m d.right (Pi.basisFun Bit _ j))
        (p % point t U m (d.left i))

theorem ProductsAt.internal (H : ProductsAt a c h t p U m d) :
    Internal a h t p U m d := by
  constructor
  · intro i u hu hn
    obtain ⟨hx,⟨b,he,hb⟩,_⟩ := active_side hu hn
    have hw := H.W _ b hx (source_away hu he)
    rw [wSupport,source_positions _ hu,he] at hw
    rw [hb]
    exact hw
  · intro i u hu hn
    obtain ⟨hx,⟨b,he,hb⟩,_⟩ := active_side hu hn
    have hy := H.Y _ b hx (source_away hu he)
    rw [basic_Y,he] at hy
    simp only [ySupport,source_positions _ hu] at hy
    rw [hb]
    exact hy

theorem ProductsAt.mixed (H : ProductsAt a c h t p U m d) : MixedAt c t p U m d := by
  intro i j
  have he := H.WY i j
  rw [ySupport,basis_position,Reduction.polar] at he
  exact he

theorem ProductsAt.rules (H : ProductsAt a c h t p U m d) (ad : Aligned t p U m d) :
    Rules a c h t p U m d := ⟨ad,H.internal,H.mixed⟩

#print axioms ProductsAt.rules
end
end FourSelmer.Pick

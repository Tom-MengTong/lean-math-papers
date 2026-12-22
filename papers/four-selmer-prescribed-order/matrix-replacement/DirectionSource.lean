import LiveEdges
/-! A surviving frequency reads one pairing per nonempty side.
The source uses selected later basis vectors and the target is the current vector. -/
open Finset Module FourSelmer.Flip FourSelmer.Reduction FourSelmer.Replace
noncomputable section
namespace FourSelmer.Chart
variable {a n : ℕ}

def src (e : Fin a ↪o Fin n) (v : Bits (Fin n)) : Vec a := fun j => v (e j)
def dst (e : Fin a ↪o Fin n) (i : Fin n) : Vec a := fun j => if e j = i then 1 else 0

def OnSide (e : Fin a ↪o Fin n) (i : Fin n) (v : Bits (Fin n)) :=
  ∀ j, v j ≠ 0 → edge e i j

lemma active_side {e : Fin a ↪o Fin n} {i : Fin n} {v : Bits (Fin n)}
    (h : OnSide e i v) (hv : v ≠ 0) :
    src e v ≠ 0 ∧ (∃ j, e j = i ∧ dst e i = Pi.basisFun F (Fin a) j) ∧
      ∀ j, src e v j ≠ 0 → i < e j := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,_⟩ := h j hj
  refine ⟨fun he => hj (congrFun he s),⟨r,rfl,?_⟩,fun k hk => (h (e k) hk).2.2⟩
  ext k
  simp [dst,Pi.basisFun_apply,Pi.single_apply,e.injective.eq_iff]

lemma side_dot {e : Fin a ↪o Fin n} {v : Bits (Fin n)} {i : Fin n}
    (h : OnSide e i v) (U : Ax a) :
    (∑ j, v j * encode e (matrices (Pi.basisFun F _) U) i j) =
      U.val (src e v) (dst e i) := by
  by_cases hv : v = 0
  · subst v
    simp [show src e 0 = 0 by rfl]
  obtain ⟨r,rfl,hr⟩ := (active_side h hv).2.1
  let z := encode e (matrices (Pi.basisFun F _) U) (e r)
  have eq : (∑ j, v j * z j) = ∑ j : Fin a, src e v j * (U.val
      (Pi.basisFun F (Fin a) j) (Pi.basisFun F (Fin a) r)) := by
    rw [← sum_subset (s₁ := univ.image e) (subset_univ _) (f:=fun j => v j * z j)
      (by
        intro j _ hj
        have : v j = 0 := by
          by_contra hn
          obtain ⟨s,hs⟩ := (h j hn).2.1
          exact hj (mem_image.mpr ⟨s,mem_univ _,hs⟩)
        rw [this,zero_mul]),sum_image e.injective.injOn]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [z,src]
    rw [encode_apply]
    change v (e j) * LinearMap.BilinForm.toMatrix (Pi.basisFun F _) U.val r j = _
    rw [LinearMap.BilinForm.toMatrix_apply,polar U]
  rw [eq,hr]
  let b := Pi.basisFun F (Fin a)
  have hh : (∑ j, src e v j • b j) = src e v := by
    simpa [b] using b.sum_repr (src e v)
  conv_rhs => rw [← hh, map_sum, LinearMap.sum_apply]
  simp [b]

abbrev L (v : Bits (Side n)) : Bits (Fin n) := fun j => v (.inl j)
abbrev R (v : Bits (Side n)) : Bits (Fin n) := fun j => v (.inr j)
variable {d : Frame n} {i : Fin n} {v : Bits (Side n)}

lemma split_live (h : live d i v) :
    OnSide d.left i (L v) ∧ OnSide d.right i (R v) :=
  ⟨fun j => h (.inl j), fun j => h (.inr j)⟩

lemma one_present (hv : v ≠ 0) : L v ≠ 0 ∨ R v ≠ 0 := by
  by_contra! he
  apply hv
  funext j
  cases j with
  | inl j => exact congrFun he.1 j
  | inr j => exact congrFun he.2 j

theorem direction_phase (h : live d i v) :
    walsh v (d.data i) =
    sgn ((first d.B).val (src d.left (L v)) (dst d.left i)) *
    sgn ((second d.B).val (src d.right (R v)) (dst d.right i)) := by
  rw [walsh,Fintype.sum_sum_type,sgn_add]
  exact congrArg₂ (· * ·)
    (congrArg sgn (side_dot (split_live h).1 (first d.B)))
    (congrArg sgn (side_dot (split_live h).2 (second d.B)))

#print axioms active_side
#print axioms direction_phase
end FourSelmer.Chart

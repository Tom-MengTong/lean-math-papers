module

public import CasselsRelations.Stable

@[expose] public section
namespace CasselsRelations.Arith
open CasselsRelations.Frame Module Classical
noncomputable section
variable {I : Type} [Fintype I] {n : ℕ}

def oddSlots (n : ℕ) (I : Type) : Column n I →ₗ[F] Vec n where
  toFun z i := z (.inl (.inl i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oddBlock (L : Tail n I) : Vec n →ₗ[F] Vec n :=
  (oddSlots n I).comp ((embed L).comp (LinearMap.inl F (Vec n) (Vec n)))

theorem oddBlock_bijective (L : Tail n I) : Function.Bijective (oddBlock L) := by
  have inj : Function.Injective (oddBlock L) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    change x + (0 + tailMap n x) = 0 at e
    rw [zero_add] at e
    by_contra hx
    let A := Finset.univ.filter fun i => x i ≠ 0
    have ne : A.Nonempty := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let i := A.max' ne
    have nz := (Finset.mem_filter.mp (A.max'_mem ne)).2
    have t : tailMap n x i = 0 := by
      change (∑ j, if i < j then x j else 0) = 0
      apply Finset.sum_eq_zero
      intro j hj
      split
      · rename_i h
        by_contra bad
        exact h.not_ge (Finset.le_max' A j (Finset.mem_filter.mpr ⟨hj,bad⟩))
      · rfl
    have m := congrFun e i
    rw [Pi.add_apply,t,add_zero] at m
    exact nz m
  exact ⟨inj,Finite.surjective_of_injective inj⟩

/-- Every error functional on the split positions reduces modulo
the transpose to the first n odd slots. -/
theorem split_pivot_reduce (L : Tail n I) (b : Dual F (Column n I)) :
    ∃ z : Column n I, ∃ c : Dual F (Vec n), ∀ w,
      b w = matrixForm L z w + c (oddSlots n I w) := by
  let A := (matrixForm L).flip.prod (oddSlots n I)
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w e
    have first : (matrixForm L).flip w = 0 := congrArg Prod.fst e
    have second : oddSlots n I w = 0 := congrArg Prod.snd e
    obtain ⟨v,rfl⟩ := (matrix_right (L := L) w).mp (fun y => DFunLike.congr_fun first y)
    have hv := (oddBlock_bijective L).1 (show oddBlock L v = oddBlock L 0 from
      second.trans (map_zero _).symm)
    rw [hv,show ((0,0) : Pair n) = 0 from rfl,map_zero]
  obtain ⟨r,e⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let f := b.comp r
  let u := f.comp (LinearMap.inl F (Dual F (Column n I)) (Vec n))
  let v := f.comp (LinearMap.inr F (Dual F (Column n I)) (Vec n))
  refine ⟨(Module.evalEquiv F (Column n I)).symm u,v,fun w => ?_⟩
  have k : b w = f (A w) := congrArg b (LinearMap.congr_fun e w).symm
  have t : f (A w) = u ((matrixForm L).flip w) + v (oddSlots n I w) := by
    change f (_,_) = f (_,0) + f (0,_)
    rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]; rfl
  exact k.trans (t.trans (congrArg (· + v (oddSlots n I w))
    (Module.apply_evalEquiv_symm_apply F _ ((matrixForm L).flip w) u).symm))


/-- A canonical remainder for the actual residue matrix, independent of
the choice of row combination and of the residue roots. -/
theorem aligned_remainder {L : Tail n I} {o : Primes.Old I}
    {q g : Site n I → ℕ} {D : ℕ} (h : Aligned o L q D)
    (hg : ∀ i, Primes.Root (q i) (g i)) (b : Dual F (Column n I)) :
    ∃! c : Dual F (Vec n), ∃ z : Column n I, ∀ w,
      b w = Matrix.toBilin' (readMatrix q g D) z w + c (oddSlots n I w) := by
  rw [h.matrix g hg]
  obtain ⟨z,c,e⟩ := split_pivot_reduce L b
  refine ⟨c,⟨z,e⟩,?_⟩
  rintro c' ⟨z',e'⟩
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := (oddBlock_bijective L).2 v
  let w := embed L (x,0)
  have r := (matrix_right (L := L) w).mpr ⟨x,rfl⟩
  have m := (e' w).symm.trans (e w)
  rw [r z',r z,zero_add,zero_add] at m
  exact m

end
end CasselsRelations.Arith

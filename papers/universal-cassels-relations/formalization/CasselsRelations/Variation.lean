module

public import CasselsRelations.Readings

@[expose] public section
/-! Realize an arbitrary sum of wedges by inert primes. The variation
here is the explicit finite sum of local bits, with no cohomology input.
It is independent of the sign and of the lifts modulo five. -/
namespace CasselsRelations.Primes
open Finset Classical Module LinearMap
noncomputable section

def change (S : Finset ℕ) (x y : ℤ) : F := ∑ l ∈ S, reading l x * reading l y

variable {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module F V]
variable {o : Old I} {t : Request I J} (s : Seed o t)
variable (e : V →ₗ[F] (J → F))

def Effect (S : Finset ℕ) (B : V → V → F) : Prop :=
  ∀ x y a c a' c', change S (scalar s.q a c (e x)) (scalar s.q a' c' (e y)) = B x y

theorem one_wedge (he : Function.Injective e) (b : ℕ) (f g : Dual F V) :
    ∃ S, Batch s.N b S ∧ S.Nonempty ∧
      Effect s e S (fun x y => f x * g y + g x * f y) := by
  obtain ⟨r,hr⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr he)
  have left (x) : r (e x) = x := DFunLike.congr_fun hr x
  let u (j : J) := f (r (Pi.single j 1))
  let v (j : J) := g (r (Pi.single j 1))
  obtain ⟨i,j,k,l,ij,jk,kl,hs,zi,fj,gk,sl⟩ := s.choose_four b u v
  let S : Finset ℕ := {i,j,k,l}
  refine ⟨S, hs, ⟨i, by simp [S]⟩, ?_⟩
  have h₁ (x a c) : reading i (scalar s.q a c (e x)) = c := by
    rw [s.scalar_read (hs.fresh i (by simp))]
    simp [test,zi]
  have h₂ (x a c) : reading j (scalar s.q a c (e x)) = c + f x := by
    rw [s.scalar_read (hs.fresh j (by simp)),test_dual (f.comp r) _ _ fj,comp_apply,left]
  have h₃ (x a c) : reading k (scalar s.q a c (e x)) = c + g x := by
    rw [s.scalar_read (hs.fresh k (by simp)),test_dual (g.comp r) _ _ gk,comp_apply,left]
  have h₄ (x a c) : reading l (scalar s.q a c (e x)) = c + f x + g x := by
    rw [s.scalar_read (hs.fresh l (by simp)),test_dual ((f+g).comp r) _ _ sl,
      comp_apply,left,LinearMap.add_apply,add_assoc]
  intro x y a c a' c'
  have hi : i ∉ ({j,k,l} : Finset ℕ) := by simp; omega
  have hj : j ∉ ({k,l} : Finset ℕ) := by simp; omega
  rw [change,show S = {i,j,k,l} from rfl,sum_insert hi,sum_insert hj,
    sum_insert (by simp [kl.ne]),sum_singleton]
  simp only [h₁,h₂,h₃,h₄,← add_assoc]
  exact quartet c c' (f x) (g x) (f y) (g y)

theorem sum_wedges {K : Type} (he : Function.Injective e) (b : ℕ)
    (u v : K → Dual F V) (D : Finset K) :
    ∃ S, Batch s.N b S ∧ S.Nonempty ∧
      Effect s e S (fun x y => ∑ i ∈ D, (u i x * v i y + v i x * u i y)) := by
  induction D using Finset.induction_on with
  | empty =>
    obtain ⟨S,h,ne,hz⟩ := one_wedge s e he b 0 0
    exact ⟨S,h,ne,by simpa using hz⟩
  | @insert i D hi ih =>
    obtain ⟨S,h,ne,eff⟩ := ih
    obtain ⟨T,ht,_,one⟩ := one_wedge s e he (max b (S.sup id)) (u i) (v i)
    obtain ⟨dis,batch⟩ := h.append ht
    refine ⟨S ∪ T,batch,ne.mono Finset.subset_union_left,?_⟩
    intro x y a c a' c'
    simp only [sum_insert hi]
    have z : change (S ∪ T) (scalar s.q a c (e x)) (scalar s.q a' c' (e y)) =
        change S (scalar s.q a c (e x)) (scalar s.q a' c' (e y)) +
        change T (scalar s.q a c (e x)) (scalar s.q a' c' (e y)) := sum_union dis
    rw [z,eff,one,add_comm]

variable [FiniteDimensional F V]

/-- For a bilinear form Q the change is its alternating symmetrization.
There is always a fresh zero quartet, including when the space is zero. -/
theorem symmetrize (he : Function.Injective e) (b : ℕ) (Q : V →ₗ[F] Dual F V) :
    ∃ S, Batch s.N b S ∧ S.Nonempty ∧ Effect s e S (fun x y => Q x y + Q y x) := by
  let d := Module.finBasis F V
  obtain ⟨S,h,ne,H⟩ := sum_wedges s e he b d.coord (fun i => Q (d i)) univ
  have eq (x y : V) : (∑ i, d.coord i x * Q (d i) y) = Q x y := by
    have a := congrArg (fun z => Q z y) (d.sum_repr x)
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at a
    exact a
  refine ⟨S,h,ne,?_⟩
  intro x y a c a' c'
  rw [H]
  simp only [sum_add_distrib]
  rw [eq,← eq y x]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end
end CasselsRelations.Primes

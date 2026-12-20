module

public import CasselsArithmetic.MixedColumn

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Primes CasselsRelations.Frame
variable {r s : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic] [(Xcurve s D).IsElliptic]
    (h : Good r D) (k : Good s D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta

theorem Reads.flip_square {z w : Closure} {σ : G} (n : z ≠ 0)
    (h : z * σ z = w^2) (v : σ w = w) : Reads (σ*σ) z 0 := by
  obtain ⟨x,u⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  have a : (x * σ x)^2 = w^2 := by rw [mul_pow,← map_pow,u,h]
  have q : σ (x * σ x) = x * σ x := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e <;> rw [e] <;> simp [v]
  refine ⟨x,u,?_⟩
  simp only [AlgEquiv.mul_apply,sign_zero,one_mul]
  have i : σ x ≠ 0 := (map_ne_zero σ).mpr (by intro b;apply n;rw [← u,b];simp)
  exact mul_left_cancel₀ i ((map_mul σ x (σ x)).symm.trans (q.trans (mul_comm _ _)))

theorem Reads.by_square {x z : Closure} {a : F} {σ : G} (q : Reads σ (x*z^2) a)
    (e : σ z = z) (n : x*z^2 ≠ 0) : Reads σ x a :=
  q.unwrap e (by intro v;apply n;simp [v])

theorem classes (M : Eight (rows h h hg)) (N : Eight (rows h k hg))
    {σ : G} (e : σ g = g) :
    Reads σ ((r.N:Closure)*s.N) (test (Tnz r D) (defect M N σ (T r D))) ∧
    Reads σ (Z r g * Z s g) (test (Pnz h hg) (defect M N σ (T r D))) := by
  have p := compare_column h k hg M N e
  have x : H r D g * H s D g = ((r.N:Closure)*s.N) * (4*g*D)^2 := by unfold H;ring
  have y : (H r D g - targetX r D g)*(H s D g - targetX s D g) =
      Z r g * Z s g * ((D:Closure)*(2*g-10)*rootFactor r g*rootFactor s g)^2 := by
    rw [branch _ _ hg,branch _ _ hg]; ring
  rw [x,y] at p
  exact ⟨p.1.by_square (by simp [e,map_ofNat]) (by rw [← x];exact mul_ne_zero (Hne h hg) (Hne k hg)),
    p.2.by_square (by simp [rootFactor,map_ofNat,e])
      (by rw [← y];exact mul_ne_zero (branch_ne h hg) (branch_ne k hg))⟩

variable {I : Type} [Fintype I]

theorem remove_ref {z : Closure} {f : I → Closure} {b : I → F} {σ : G}
    (p : ∀ i, Reads σ (z * f i) (b i)) (ev : Even (Fintype.card I))
    (n : z ≠ 0) (q : σ z = z) :
    Reads σ (∏ i, f i) (∑ i, b i) := by
  have u := Reads.prod (S := Finset.univ) (f := fun i => z * f i) (c := b) (fun i _ => p i)
  obtain ⟨m,t⟩ := ev
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,t,pow_add,
    ← sq,mul_comm] at u
  exact u.unwrap (by rw [map_pow,q]) (pow_ne_zero _ n)

def sumGap {D : ℕ} {r : Row} [(Xcurve r D).IsElliptic]
    (h : Good r D) {g : Closure} (hg : g^2 = 5)
    {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic] (w : ∀ i, Good (b i) D)
    (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (σ : G) : (Xcurve r D).TorsionCoeff 2 →+ (Xcurve r D).TorsionCoeff 2 :=
  ∑ i, defect M (L i) σ

variable {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic] (w : ∀ i, Good (b i) D)
    (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))

theorem on_split (ev : Even (Fintype.card I)) {σ : G} (e : σ g = g) :
    Reads σ (∏ i, ((b i).N:Closure)) (test (Tnz r D) (sumGap h hg w M L σ (T r D))) ∧
    Reads σ (∏ i, Z (b i) g) (test (Pnz h hg) (sumGap h hg w M L σ (T r D))) := by
  simp only [sumGap,AddMonoidHom.finsetSum_apply,map_sum]
  exact ⟨remove_ref (fun i => (classes h (w i) hg M (L i) e).1) ev
      (by exact_mod_cast Int.natAbs_ne_zero.mp h.n) (by simp),
    remove_ref (fun i => (classes h (w i) hg M (L i) e).2) ev (Zne h hg)
      (by simp [Z,e])⟩

theorem multiply (σ τ : G) (z : (Xcurve r D).TorsionCoeff 2) :
    sumGap h hg w M L (σ*τ) z =
      σ • sumGap h hg w M L τ z + sumGap h hg w M L σ (τ • z) := by
  simp only [sumGap,AddMonoidHom.finsetSum_apply,defect_product,Finset.sum_add_distrib,Finset.smul_sum]

/-- No inert test prime or determinant computation is needed for the first column.
In the other coset the P-reading at σ² is the T-reading at σ. -/
theorem lower_zero (ev : Even (Fintype.card I)) {a : ℤ}
    (j : (∏ i, (b i).N) = a^2) (σ : G) :
    test (Tnz r D) (sumGap h hg w M L σ (T r D)) = 0 := by
  have c : (∏ i, ((b i).N:Closure)) = (a:Closure)^2 := by exact_mod_cast j
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((mapped_label hg σ).trans hg.symm) with e|e
  · apply (on_split h hg w M L ev e).1.unique
    · rw [c];exact Reads.square (by simp)
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Int.natAbs_ne_zero.mp (w i).n
  have fixed : (σ*σ) g = g := by simp [AlgEquiv.mul_apply,e]
  have m := (on_split h hg w M L ev fixed).2
  rw [multiply,actionT,first_test h hg _ σ e] at m
  have n : (∏ i, Z (b i) g) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Zne (w i) hg
  apply m.unique _ n
  apply Reads.flip_square (w := (a:Closure)) n _ (by simp)
  rw [map_prod,← Finset.prod_mul_distrib,← c]
  exact Finset.prod_congr rfl fun i _ => by
    rw [show σ (Z (b i) g) = Z (b i) (-g) by simp [Z,e],norm (b i) hg]

end Mixed
end
end CasselsRelations.Arith

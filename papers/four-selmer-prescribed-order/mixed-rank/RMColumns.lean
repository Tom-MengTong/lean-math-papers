import RMInterval
/-! A mixed matrix presented by formal columns. Only the corrected
columns indexed by j are tested on the curve. -/
open Finset Module FourSelmer.Replace FourSelmer.Chart FourSelmer.Flip FourSelmer.Reduction
namespace FourSelmer.Diag
noncomputable section
open scoped Classical

abbrev Const := ℕ → ℕ → Bit

def coeff (E : Panel) (C : Const) (p a q : ℕ) : Bit :=
  C a q + if a = q then (E a).diag p else 0

def left (E : Panel) (S : Finset ℕ) (p : ℕ) := S.filter fun q => (E q).row p

structure Columns {n : ℕ} (d : Frame n) (E : Panel) (C : Const) (p : ℕ) (S H : Finset ℕ) where
  index : Fin d.a → ℕ
  correct : Fin d.b → Finset ℕ
  injective : Function.Injective index
  rows : univ.image index = left E S p
  targets : ∀ q ∈ S, (E q).col p → q ∈ H ∨ ∃ j, q ∈ correct j ∧
    ∀ i ∈ correct j, i ≠ q → i ∈ H
  values : ∀ i j,
    d.B.val (Pi.basisFun Bit _ i,0) (0,Pi.basisFun Bit _ j) =
    ∑ q ∈ correct j, coeff E C p (index i) q

namespace Columns
variable {n p : ℕ} {d : Frame n} {E : Panel} {C : Const} {S H : Finset ℕ}
  (A : Columns d E C p S H)

def eval (q : ℕ) : Flip.Vec d.a →ₗ[F] F where
  toFun x := ∑ i, x i * coeff E C p (A.index i) q
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' c x := by simp [mul_sum,mul_assoc]

def pivMap : Flip.Vec d.a →ₗ[F] (↥H → F) := LinearMap.pi fun q => A.eval q.val

theorem on_basis (j : Fin d.b) (x : Flip.Vec d.a) :
    (mixed d.B).flip x (Pi.basisFun Bit _ j) =
      ∑ q ∈ A.correct j, A.eval q x := by
  let y := Pi.basisFun Bit _ j
  let e := Pi.basisFun F (Fin d.a)
  have hx : (∑ i, x i • e i) = x := by simpa [e] using e.sum_repr x
  have h : ∀ i, mixed d.B y (e i) = ∑ q ∈ A.correct j, coeff E C p (A.index i) q := by
    intro i
    rw [← A.values,polar d.B]
    rfl
  change mixed d.B y x = _
  conv_lhs => rw [←hx,map_sum]
  simp only [map_smul,smul_eq_mul,h,mul_sum]
  rw [sum_comm]
  rfl

abbrev kernel := LinearMap.ker (mixed d.B).flip
def extra : kernel (d:=d) →ₗ[F] (↥H → F) := A.pivMap.comp (kernel (d:=d)).subtype
abbrev tight := LinearMap.ker A.extra

lemma pivot_zero (x : A.tight) (q : ℕ) (hq : q ∈ H) :
    A.eval q x.val.val = 0 :=
  congrFun (LinearMap.mem_ker.mp x.property) ⟨q,hq⟩

lemma killed (x : A.tight) (q : ℕ) (hq : q ∈ S) (hc : (E q).col p) :
    A.eval q x.val.val = 0 := by
  rcases A.targets q hq hc with he | ⟨j,hj,hs⟩
  · exact A.pivot_zero x q he
  have hm := A.on_basis j x.val.val
  rw [LinearMap.mem_ker.mp x.val.property,LinearMap.zero_apply,sum_eq_single_of_mem q hj
    (fun i hi hne => A.pivot_zero x i (hs i hi hne))] at hm
  exact hm.symm

#print axioms killed
end Columns
end
end FourSelmer.Diag

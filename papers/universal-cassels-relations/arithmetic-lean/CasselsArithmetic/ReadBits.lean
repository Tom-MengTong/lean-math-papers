module

public import CasselsArithmetic.ThinSlots
public import CasselsArithmetic.TransposeSlot

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} [Fintype J] {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f) (v : covered o r)

section
variable {M : Type} [AddCommGroup M]

def active (l : M →+ F) : F := if l = 0 then 0 else 1

theorem active_zero (l : M →+ F) : active l = 0 ↔ l = 0 := by simp [active]

theorem ThinSlot.eval (m : ThinSlot M) (l : M →+ F) (x : M) (nx : x ≠ 0) :
    l x = active l := by
  obtain ⟨b,e⟩ := m
  have k := (e x).resolve_left nx
  subst b
  by_cases a : l = 0
  · simp [a,active]
  have q : l x ≠ 0 := by
    intro t
    apply a
    apply AddMonoidHom.ext
    intro y
    rcases e y with rfl|rfl
    · exact map_zero _
    · exact t
  rw [active,ite_eq_right a];exact (binary _).resolve_left q

theorem ThinSlot.ext (m : ThinSlot M) {l l' : M →+ F} (e : active l = active l') :
    l = l' := by
  ext x
  by_cases a : x = 0
  · simp [a]
  rw [m.eval _ _ a,m.eval _ _ a,e]

theorem ThinSlot.read (m : ThinSlot M) (l : M →+ F) (x : M) (b : F)
    (e : x = 0 ↔ b = 0) : l x = b * active l := by
  by_cases z : b = 0
  · rw [e.mpr z,map_zero,z,zero_mul]
  rw [m.eval _ _ (mt e.mp z),(binary b).resolve_left z,one_mul]
end

def sitePrime {J : Type} {f g : J → ℕ} {D : ℕ} (t : SplitData D f g) (i : J) :
    Nat.Primes := ⟨f i,t.pr i⟩

def bits {g : J → ℕ} (t : SplitData D f g) (a : CompatibleReads ψ τ) :
    (J → F) := fun i => active (M:=LocalError ψ (fp (sitePrime t i))) (a.val (sitePrime t i))

include d h c s v in
set_option maxHeartbeats 1000000 in
/-- For each column j the corresponding signed global scalar has no
outside error. Its error at i is nonzero exactly when R(j,i) = 1. -/
theorem bits_row {g : J → ℕ} (t : SplitData D f g) (a : CompatibleReads ψ τ)
    (j : J) : (∑ i, readMatrix f g D j i * bits ψ τ t a i) = 0 := by
  let w : (J → F) := Pi.single j 1
  obtain ⟨η,k⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨b,e⟩ := intRow_exists ψ k (sourceScalar_ne t w)
  let Fp := fun p : Nat.Primes => a.val p (diagonal ψ τ b (fp p))
  have supp : Function.support Fp ⊆ ↑(Finset.univ.image (sitePrime t)) := by
    intro p hp
    by_contra bad
    have out : ∀ i, p.val ≠ f i := fun i z =>
      bad (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Subtype.ext z.symm⟩)
    let _ : Fact p.val.Prime := ⟨p.property⟩
    have zero : diagonal ψ τ b (fp p) = 0 :=
      (intRow_zero ψ d h.only_two.1 k τ e p.val).mpr (off_split_hit h c s v w out)
    exact hp ((congrArg (a.val p) zero).trans (map_zero _))
  have r : ∑ᶠ p, Fp p = 0 := a.property b
  have inj : Function.Injective (sitePrime t) :=
    fun _ _ z => t.inj (congrArg Subtype.val z)
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_image inj.injOn] at r
  refine Eq.trans ?_ r
  apply Finset.sum_congr rfl
  intro i _
  let _ : Fact (f i).Prime := ⟨t.pr i⟩
  apply Eq.symm
  refine ThinSlot.read (retained_thin ψ τ d h s v (sitePrime t i) (.inr ⟨i,rfl⟩)) (a.val (sitePrime t i)) (diagonal ψ τ b (fp (sitePrime t i))) (readMatrix f g D j i) ?_
  have eq := (intRow_zero ψ d h.only_two.1 k τ e (f i)).trans (split_hit h s v t w i)
  simp [w,Pi.single_apply,mul_ite] at eq
  exact eq

include d h c s v in
theorem bits_space {g : J → ℕ} (t : SplitData D f g) (a : CompatibleReads ψ τ) :
    passes D f (bits ψ τ t a) 0 0 :=
  (t.target_passes _).mpr ((row_zeros _ _).mp (bits_row ψ τ d h c s v t a))

end
end CasselsRelations.Arith

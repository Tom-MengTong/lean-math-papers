module

public import CasselsRelations.Forms

@[expose] public section

/-! Finite frame of Proposition 4.2. A pair (x,k) indexes the xi-columns
and the k-columns in that order. The leading 2n positions are written
as two arrays (odd positions, even positions). -/
namespace CasselsRelations.Frame
open LinearMap
noncomputable section
variable {n : ℕ}

def dot {I : Type} [Fintype I] (x y : I → F) : F := ∑ i, x i * y i
def mass (x : Vec n) : F := ∑ i, x i

def tailMap (n : ℕ) : Vec n →ₗ[F] Vec n where
  toFun x i := ∑ j, if i < j then x j else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum,smul_eq_mul,mul_ite]

theorem triangle (x y : Vec n) :
    dot x (tailMap n y) + dot (tailMap n x) y + dot x y = mass x * mass y := by
  have swap : dot (tailMap n x) y = ∑ i, ∑ j, if j < i then x i * y j else 0 := by
    simp only [dot,tailMap,coe_mk,AddHom.coe_mk,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
  have diag : dot x y = ∑ i, ∑ j, if i = j then x i * y j else 0 := by
    simp [dot]
  rw [swap,diag]
  unfold mass
  rw [Finset.sum_mul]
  simp only [dot,tailMap,coe_mk,AddHom.coe_mk,Finset.mul_sum,mul_ite,mul_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp
  · simp [h,Ne.symm h.ne,not_lt.mpr h.le]

abbrev Pair (n : ℕ) := Vec n × Vec n

def leading (n : ℕ) : Pair n →ₗ[F] Pair n :=
  let x := fst F (Vec n) (Vec n)
  let v := snd F (Vec n) (Vec n) + (tailMap n).comp x
  (x + v).prod v

theorem leading_injective (n : ℕ) : Function.Injective (leading n) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,k⟩ h
  change (x + (k + tailMap n x),k + tailMap n x) = (0,0) at h
  have hk := congrArg Prod.snd h
  change k + tailMap n x = 0 at hk
  rw [hk, add_zero] at h
  have hx : x = 0 := congrArg Prod.fst h
  simp [hx] at hk
  simp [hx,hk]

def polar (x y : Pair n) : F :=
  dot x.1 y.1 + dot x.2 y.2 + mass (x.1+x.2) * mass (y.1+y.2)

theorem dot_add {I : Type} [Fintype I] (x y z : I → F) :
    dot (x+y) z = dot x z + dot y z := by simp [dot,add_mul,Finset.sum_add_distrib]
theorem dot_right {I : Type} [Fintype I] (x y z : I → F) :
    dot x (y+z) = dot x y + dot x z := by simp [dot,mul_add,Finset.sum_add_distrib]

theorem polar_leading (x y : Pair n) :
    polar (leading n x) (leading n y) = dot x.1 y.2 + dot x.2 y.1 := by
  let v := x.2 + tailMap n x.1
  let w := y.2 + tailMap n y.1
  change dot (x.1+v) (y.1+w) + dot v w + mass (x.1+v+v) * mass (y.1+w+w) = _
  have hv : x.1+v+v=x.1 := by funext i; simp [add_assoc,twice]
  have hw : y.1+w+w=y.1 := by funext i; simp [add_assoc,twice]
  rw [hv,hw, dot_add, dot_right x.1 y.1 w, dot_right v y.1 w, add_assoc (_+_) (_ + _),
    add_assoc (dot v _) (dot v w), twice,add_zero]
  unfold v w
  rw [dot_add, dot_right, ← triangle]
  generalize dot x.1 y.1 = a, dot x.1 (tailMap n y.1) = b, dot (tailMap n x.1) y.1 = c
  calc
    _ = (dot x.1 y.2 + dot x.2 y.1) + ((a+b+c)+(a+b+c)) := by ring
    _ = _ := by rw [twice,add_zero]

/-- Adding rows only changes the lower left block of the basis change. -/
abbrev Positions (n : ℕ) (I : Type) := Pair n × (I → F)

variable {I : Type} [Fintype I]
def changeMap (L : Pair n →ₗ[F] (I → F)) : Positions n I →ₗ[F] Positions n I :=
  let x := fst F (Pair n) (I → F)
  ((leading n).comp x).prod (snd F _ _ + L.comp x)

def basisChange (L : Pair n →ₗ[F] (I → F)) : Positions n I ≃ₗ[F] Positions n I := by
  have h : Function.Injective (changeMap L) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,z⟩ hz
    change (leading n x,z+L x) = (0,0) at hz
    have hx : leading n x = 0 := congrArg Prod.fst hz
    have hx' := ((leading n).map_eq_zero_iff (leading_injective n)).mp hx
    simp [hx'] at hz
    simp [hx',hz]
  exact LinearEquiv.ofBijective _ ⟨h,injective_iff_surjective.mp h⟩

def model (x y : Positions n I) : F := dot x.1.1 y.1.2 + dot x.2 y.2
def R (L : Pair n →ₗ[F] (I → F)) (x y : Positions n I) : F :=
  model ((basisChange L).symm x) ((basisChange L).symm y)

theorem reciprocity (L : Pair n →ₗ[F] (I → F)) (x y : Positions n I) :
    R L x y + R L y x = polar x.1 y.1 := by
  obtain ⟨a,rfl⟩ := (basisChange L).surjective x
  obtain ⟨b,rfl⟩ := (basisChange L).surjective y
  simp only [R, LinearEquiv.symm_apply_apply]
  change model a b + model b a = polar (leading n a.1) (leading n b.1)
  rw [polar_leading, model, model]
  have comm {J : Type} [Fintype J] (v w : J → F) : dot v w = dot w v := by
    simp [dot,mul_comm]
  rw [comm b.2,comm b.1.1,add_add_add_comm,twice,add_zero]

theorem left_radical (L : Pair n →ₗ[F] (I → F)) (x : Positions n I) :
    (∀ y, R L (basisChange L x) y = 0) ↔ x.1.1 = 0 ∧ x.2 = 0 := by
  classical
  simp only [R,LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    constructor
    · funext i
      simpa [model,dot,Pi.single_apply] using h (basisChange L ((0,Pi.single i 1),0))
    · funext i
      simpa [model,dot,Pi.single_apply] using h (basisChange L ((0,0),Pi.single i 1))
  · rintro ⟨a,b⟩ y
    simp [model,a,b,dot]

theorem right_radical (L : Pair n →ₗ[F] (I → F)) (x : Positions n I) :
    (∀ y, R L y (basisChange L x) = 0) ↔ x.1.2 = 0 ∧ x.2 = 0 := by
  classical
  simp only [R,LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    constructor
    · funext i
      simpa [model,dot,Pi.single_apply] using h (basisChange L ((Pi.single i 1,0),0))
    · funext i
      simpa [model,dot,Pi.single_apply] using h (basisChange L ((0,0),Pi.single i 1))
  · rintro ⟨a,b⟩ y
    simp [model,a,b,dot]

end
end CasselsRelations.Frame

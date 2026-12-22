import ZVPoint

/-! Use a normalized affine point or the special point at infinity
when the source character is locally trivial. The latter has both
signs chosen using the actual localization of the global square root. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta Mixed
variable {K : Type} [Field K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def Stable (x : L) : Prop := ∀ g : G, g x = x

structure SamplePoint (s m n u v w t : L) : Prop where
  fu : Stable u
  fv : Stable v
  fw : Stable w
  left : u^2 - s^2*v^2 = m*t^2
  right : u^2 - s^2*w^2 = n*t^2
  chart : t = 1 ∨ t = 0 ∧ u = s ∧ v = 1 ∧ w = 1

open Classical
def factor (s u v w t : L) : L := if t = 0 then 1 else s*(v+w)*(u+s*v)

variable {s m n u v w t a b : SeparableClosure K}

theorem SamplePoint.flip (r : SamplePoint s m n u v w t) : SamplePoint s n m u w v t :=
  ⟨r.fu,r.fw,r.fv,r.right,r.left,r.chart.imp_right fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩

theorem SamplePoint.sep [CharZero K] (r : SamplePoint s m n u v w t) (d : m ≠ n) :
    v+w ≠ 0 := by
  rcases r.chart with h|⟨_,_,q,l⟩
  · have p := r.left
    have z := r.right
    rw [h,one_pow,mul_one] at p z
    intro e
    apply d
    linear_combination z - p - s^2*(v-w)*e
  rw [q,l]
  norm_num

theorem SamplePoint.factor_ne (r : SamplePoint s m n u v w t) (h : s ≠ 0)
    (k : v+w ≠ 0) (l : m ≠ 0) : factor s u v w t ≠ 0 := by
  rcases r.chart with e|e
  · have f : (u+s*v)*(u-s*v) = m := by
      have j := r.left
      rw [e,one_pow,mul_one] at j
      linear_combination j
    rw [factor,e,ite_eq_right one_ne_zero]
    exact mul_ne_zero (mul_ne_zero h k) (left_ne_zero_of_mul (f.trans_ne l))
  rw [factor,e.1,ite_eq_left rfl]
  exact one_ne_zero

variable [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
    {x : Z1 (AbsoluteGaloisGroup K) (X.TorsionCoeff 2)} {A : CharBit K}
    {T U V : X.TorsionCoeff 2} {e i j : SeparableClosure K}

theorem at_sample (p : ∀ g : G, x.val g = select T (A.bit g))
    (b : Face T e) (y : Face U i) (z : Face V j) (E : Roots (X⁄L) e i j)
    (h : Controlled A s) (r : SamplePoint s (i-e) (j-e) u v w t) :
    ∃ f : Lift x, FromPoint f ∧
      Reads f A y.nz (factor s u v w t) ∧ Reads f A z.nz (factor s u w v t) := by
  rcases r.chart with k|⟨k,d,_⟩
  · have v₁ : u^2 - (s*v)^2 = i-e := by simpa [mul_pow,k] using r.left
    have v₂ : u^2 - (s*w)^2 = j-e := by simpa [mul_pow,k] using r.right
    obtain ⟨f,a,l,m⟩ := from_chord p b y z E v₁ v₂ r.fu
      (fun g => by rw [map_mul,h.act,r.fv,mul_assoc])
      (fun g => by rw [map_mul,h.act,r.fw,mul_assoc])
    refine ⟨f,a,?_,?_⟩
    · rwa [factor,k,ite_eq_right one_ne_zero,mul_comm (s*_),mul_add]
    rwa [factor,k,ite_eq_right one_ne_zero,add_comm w v,mul_comm (s*_),mul_add]
  have l (g : G) : A.bit g = 0 := (h.fixed g).mp (d ▸ r.fu g)
  obtain ⟨f,o,i⟩ := split_lift p l
  simp only [factor,k]
  exact ⟨f,o,i _,i _⟩

#print axioms at_sample
end FourSelmer.Bridge

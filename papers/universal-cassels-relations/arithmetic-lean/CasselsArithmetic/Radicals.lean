module

public import CasselsArithmetic.Halves

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

abbrev Closure := SeparableClosure ℚ

/-- Both radical choices depend on D and the label g, never on the row. -/
def radU (D : ℕ) (g : Closure) := Classical.choose
  (IsAlgClosed.exists_pow_nat_eq ((D:Closure)*(10+2*g)) (show 0 < 2 by decide))
def radV (D : ℕ) (g : Closure) := Classical.choose
  (IsAlgClosed.exists_pow_nat_eq (4*g*(D:Closure)) (show 0 < 2 by decide))

theorem radU_sq (D : ℕ) (g : Closure) : radU D g ^ 2 = (D:Closure)*(10+2*g) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ (show 0 < 2 by decide))
theorem radV_sq (D : ℕ) (g : Closure) : radV D g ^ 2 = 4*g*(D:Closure) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq _ (show 0 < 2 by decide))

def first (r : Row) (D : ℕ) (g : Closure) := radU D g * ((r.A:Closure)+g*r.B)
def second (r : Row) (D : ℕ) (g : Closure) := radV D g * (r.W:Closure)

variable {r : Row} {D : ℕ} {g : Closure}

theorem first_sq (r : Row) (D : ℕ) (hg : g^2 = 5) :
    first r D g ^ 2 = targetX r D g := by
  rw [first,mul_pow,radU_sq,target_factor r D g hg]

theorem delta_sq (r : Row) (D : ℕ) (hg : g^2 = 5) :
    first r D g ^ 2 - second r D g ^ 2 = targetX r D (-g) := by
  rw [first_sq _ _ hg,second,mul_pow,radV_sq,targetX,targetX]
  ring

theorem rad_data (h : Good r D) (hg : g^2 = 5) :
    HalfData (-2*coeffA r D) (coeffT r D) (first r D g) (second r D g) := by
  have non := (h.roots_ne hg).2
  have alt := (h.roots_ne (show (-g)^2 = 5 by rw [neg_sq,hg])).2
  have p := h.d
  have w : (r.W:Closure) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp h.w
  have gn : g ≠ 0 := by intro a;rw [a] at hg;norm_num at hg
  constructor
  · rw [first_sq _ _ hg,second,mul_pow,radV_sq,targetX]
    push_cast
    ring
  · rw [delta_sq _ _ hg,first_sq _ _ hg,← norm_relation]
    unfold coeffB targetX
    push_cast
    linear_combination 4*(r.W:Closure)^4*(D:Closure)^2*hg
  · intro a
    apply non
    rw [← first_sq _ _ hg,a];simp
  · intro a
    have q : 4*g*(D:Closure)*(r.W:Closure)^2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) gn) (by exact_mod_cast p.ne'))
        (pow_ne_zero _ w)
    apply q
    rw [← radV_sq,← mul_pow,← second,a];simp
  · rwa [delta_sq _ _ hg]

theorem opposite_label (hg : g^2 = 5) : (-g)^2 = 5 := by rw [neg_sq,hg]

theorem split_sum (h : Good r D) (hg : g^2 = 5)
    [(model (-2*coeffA r D) (coeffT r D)).IsElliptic] :
    pointAt (rad_data h hg).root + pointAt (rad_data h (opposite_label hg)).root =
      .some 0 0 marked_smooth := by
  have ne : first r D g ^ 2 ≠ first r D (-g) ^ 2 := by
    rw [first_sq _ _ (opposite_label hg),← delta_sq _ _ hg]
    exact fun t => (pow_ne_zero 2 (rad_data h hg).vn) (by linear_combination t)
  rw [pointAt,pointAt,Point.add_of_X_ne ne,Point.some.injEq]
  simp only [Affine.slope,ite_eq_right ne,sub_zero,zero_div,addY,negY,negAddY,addX,
    HalfData.c1,HalfData.c2,HalfData.c3,zero_mul,mul_zero,zero_sub,sub_self]
  rw [first_sq _ _ hg,first_sq _ _ (opposite_label hg)]
  unfold targetX
  push_cast
  constructor <;> ring

end
end CasselsRelations.Arith

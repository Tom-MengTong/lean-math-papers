module

public import CasselsArithmetic.Nonsquares

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {a b : ℚ} [(model a b).IsElliptic]
local notation "red" => (PadicInt.toZMod (p := p))
local notation "Qp" => ℚ_[p]
local notation "Zp" => ℤ_[p]

theorem nonzero_of_red {z : Zp} (h : red z ≠ 0) : (z : Qp) ≠ 0 := by
  intro e
  have h0 : z = 0 := PadicInt.coe_inj.mp (by simpa using e)
  exact h (by rw [h0,map_zero])

theorem odd_5 (hp : 2 < p) {z : Zp} (hz : red z ≠ 0) (n : ¬IsSquare (5:ZMod p))
    {k : Qp} (e : (b:Qp) = 5*k^2) : hit a b (z : Qp) := by
  by_cases s : IsSquare (red z)
  · exact hit_square (nonzero_of_red hz) ((unit_square hp hz).mpr s)
  apply (hit_five (a := a) e).square_mul_iff (nonzero_of_red hz)
  have f : red (5*z) = 5*red z := by rw [map_mul,map_ofNat]
  have t := (unit_square hp (show red (5*z) ≠ 0 by rw [f]; exact mul_ne_zero (nonsq_ne n) hz)).mpr
    (by rw [f]; exact nonsq_pair n s)
  simpa only [PadicInt.coe_mul,show ((5:Zp):Qp) = 5 by
    simpa using PadicInt.coe_natCast (p := p) 5] using t

theorem odd_split (hp : 2 < p) {z u v : Zp} (hz : red z ≠ 0)
    (sm : (u:Qp)+v = -(a:Qp)) (pr : (u:Qp)*v = (b:Qp))
    (node : red u = red v → ¬IsSquare (red u)) : hit a b (z:Qp) := by
  have m := nonzero_of_red hz
  by_cases s : IsSquare (red z)
  · exact hit_square m ((unit_square hp hz).mpr s)
  have test (x : Zp) (h : ¬IsSquare (red x))
      (c : IsSquare ((x:Qp)*(x-u)*(x-v))) : hit a b (z:Qp) := by
    have e := nonsq_ne h
    have sc := (unit_square hp (show red (x*z) ≠ 0 by rw [map_mul]; exact mul_ne_zero e hz)).mpr
      (by rw [map_mul]; exact nonsq_pair h s)
    apply (hit_iff m).mpr
    refine Or.inr (Or.inr ⟨x,nonzero_of_red e,by rw [← PadicInt.coe_mul];exact sc,?_⟩)
    rwa [show (x:Qp)*(x^2+(a:Qp)*x+(b:Qp)) = (x:Qp)*(x-u)*(x-v) by
      linear_combination (x:Qp)^2 * sm - (x:Qp) * pr]
  by_cases e : IsSquare (red u)
  · by_cases f : IsSquare (red v)
    · obtain ⟨t,n,c,d⟩ := cubic_witness (fun h => node h e) e f s
      let x : Zp := t.val
      have eq : red x = t := by simp [x]
      apply test x (by rw [eq];exact n)
      have r : red (x*(x-u)*(x-v)) = t*(t-red u)*(t-red v) := by simp [eq]
      have l := (unit_square hp (r.symm ▸ c : red (x*(x-u)*(x-v)) ≠ 0)).mpr (r.symm ▸ d)
      simpa only [PadicInt.coe_mul,PadicInt.coe_sub] using l
    · apply test v f; simp
  · apply test u e; simp

def halfA (r : Row) := 5*(r.A*r.A + 2*r.A*r.B + 5*r.B*r.B)
theorem twice_half (r : Row) : r.a = 2 * halfA r := by unfold Row.a halfA;ring

end
end CasselsRelations.Arith

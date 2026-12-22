import ZUNorm
import ZUSign

/-! A square root of a specific norm-conic expression gives the scalar
correction. The formula is valid for either local branch of sqrt A. -/
noncomputable section
open scoped Classical
namespace FourSelmer.Bridge
variable {K : Type*} [Field K]

theorem map_gamma (g : K →+* K) (s a b n : K)
    (i : g a = a) (j : g b = b) (m : g n = n) :
    g (gamma s a b n) = gamma (g s) a b n := by
  simp [gamma,i,j,m,map_ofNat]

theorem norm_move (g : K →+* K) {s h : K} {i j : Bit}
    (x : g s = eps i*s) (y : g h = eps j*h) :
    g (2*s/h) = eps (i+j)*(2*s/h) := by
  rw [map_div₀,map_mul,map_ofNat,x,y,eps_mul]
  rcases bits i with rfl|rfl <;> rcases bits j with rfl|rfl <;>
    simp [div_neg_eq_neg_div, neg_div]

def correction (k z : K) (u : Bit) (w : K) : Bit := if w = branch k z u then 0 else 1

theorem branch_square {s h z a b n : K} (r : h^2 = -n) (e : a^2-s^2*b^2 = n)
    (p : z^2 = gamma s a b n) (ne : n ≠ 0) (nz : z ≠ 0) (i : Bit) :
    (branch (2*s/h) z i)^2 = gamma (eps i*s) a b n := by
  rcases bits i with rfl|rfl
  · simpa [branch] using p
  simp only [branch,one_ne_zero,ite_false,eps_one,neg_one_mul,div_pow]
  rw [div_eq_iff (pow_ne_zero 2 nz),p,mul_comm (gamma (-s) a b n),gamma_norm e r ne,div_pow]

theorem root_move (g : K →+* K) {s h z a b n : K} (r : h^2 = -n)
    (e : a^2-s^2*b^2 = n) (p : z^2 = gamma s a b n) (ne : n ≠ 0) (nz : z ≠ 0)
    {i : Bit} (x : g s = eps i*s) (u : g a = a) (v : g b = b) (m : g n = n) :
    g z = eps (correction (2*s/h) z i (g z))*branch (2*s/h) z i := by
  have t : (g z)^2 = (branch (2*s/h) z i)^2 := by
    rw [← map_pow,p,map_gamma g s a b n u v m,x,branch_square r e p ne nz]
  unfold correction
  split
  · next l => rw [eps_zero,one_mul,l]
  next l => rw [eps_one,neg_one_mul];exact (sq_eq_sq_iff_eq_or_eq_neg.mp t).resolve_left l

theorem root_fixed (k z w : K) (l : w = eps (correction k z 0 w)*branch k z 0) :
    w = eps (correction k z 0 w)*z := l

#print axioms norm_move
#print axioms root_move
end FourSelmer.Bridge

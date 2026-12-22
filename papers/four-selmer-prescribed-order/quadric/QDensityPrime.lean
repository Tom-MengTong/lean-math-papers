import QRectangle
import ConicInversion

/-! There are at least p³/2 addresses over every good prime. A bound
for the quadratic Gauss sum suffices, including at the prime 3. -/
open Finset Real FourSelmer.NormGrid
namespace FourSelmer.Arc.Census
open scoped Classical
noncomputable section

def points (G : Rect) (R : ℕ) [NeZero R] := univ.filter (G.good (R:=R))
def count (G : Rect) (R : ℕ) [NeZero R] := (points G R).card

def eval {R : ℕ} (G : Rect) (u : Vec4 R) :=
  (G.c*u.1.1^2-G.A*u.1.2^2) + (G.d*u.2.1^2-G.B*u.2.2^2) - (G.b : ZMod R)

lemma valid {R : ℕ} {G : Rect} {x : Vec4 R} : eval G x = 0 ↔ G.good x :=
  sub_eq_zero

variable {p : ℕ} [Fact p.Prime] {G : Rect}
def moment (G : Rect) (a : ZMod p) : ℂ :=
  ∑ x : Vec4 p, ZMod.stdAddChar (eval G x * a)

private lemma pairs {T : Type} [Fintype T] (f g : T → ℂ) :
    (∑ j : T × T, f j.1 * g j.2) = (∑ i, f i)*(∑ i, g i) := by
  rw [Fintype.sum_prod_type,sum_mul_sum]

private lemma four_sum (k : ℂ) (f g r s : ZMod p → ℂ) :
    (∑ x : Vec4 p, k * (f x.1.1 * g x.1.2 * (r x.2.1 * s x.2.2))) =
      k * ((∑ i, f i)*(∑ i, g i) * ((∑ i, r i)*(∑ i, s i))) := by
  rw [←mul_sum,pairs (fun x : ZMod p × ZMod p => f x.1 * g x.2)
    (fun x : ZMod p × ZMod p => r x.1 * s x.2),pairs,pairs]

lemma split (G : Rect) (a : ZMod p) :
    moment G a = ZMod.stdAddChar (-(G.b:ZMod p)*a) *
    ((Conic.G ((G.c:ZMod p)*a) * Conic.G (-(G.A:ZMod p)*a)) *
      (Conic.G ((G.d:ZMod p)*a) * Conic.G (-(G.B:ZMod p)*a))) := by
  have eq (x : Vec4 p) : eval G x * a = -(G.b:ZMod p)*a +
      (((G.c:ZMod p)*a)*x.1.1^2 + (-(G.A:ZMod p)*a)*x.1.2^2 +
      (((G.d:ZMod p)*a)*x.2.1^2 + (-(G.B:ZMod p)*a)*x.2.2^2)) := by
    unfold eval
    ring
  simp only [moment,eq,AddChar.map_add_eq_mul,Conic.G]
  exact four_sum _ (fun x => ZMod.stdAddChar (((G.c:ZMod p)*a)*x^2))
    (fun x => ZMod.stdAddChar ((-(G.A:ZMod p)*a)*x^2))
    (fun x => ZMod.stdAddChar (((G.d:ZMod p)*a)*x^2))
    (fun x => ZMod.stdAddChar ((-(G.B:ZMod p)*a)*x^2))

lemma bound (h : G.reg p) {a : ZMod p} (u : a ≠ 0) : ‖moment G a‖ ≤ (p:ℝ)^2 := by
  have nz : ((2*G.b*G.c*(-G.A)*G.d*(-G.B) : ℤ):ZMod p) ≠ 0 := by
    intro e
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h.2
      (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e))
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,ne_eq,mul_eq_zero,not_or] at nz
  obtain ⟨⟨⟨⟨⟨t,_⟩,i⟩,j⟩,k⟩,l⟩ := nz
  rw [split,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul,norm_mul,norm_mul,norm_mul]
  have b (e f : ZMod p) (he : e ≠ 0) (hf : f ≠ 0) :
      ‖Conic.G (e*a)‖ * ‖Conic.G (f*a)‖ ≤ p :=
    (mul_le_mul (Conic.gauss_norm t (mul_ne_zero he u)) (Conic.gauss_norm t (mul_ne_zero hf u))
      (norm_nonneg _) (sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg _))
  rw [sq]
  exact mul_le_mul (b _ _ i j) (b _ _ k l) (by positivity) (by positivity)

lemma zeroth (G : Rect) : moment G (0:ZMod p) = (p:ℂ)^4 := by
  simp [moment,AddChar.map_zero_eq_one,Vec4,Four,ZMod.card]
  ring

lemma total (G : Rect) (p : ℕ) [Fact p.Prime] :
    ∑ a : ZMod p, moment G a = (count G p:ℂ)*p := by
  rw [show (∑ a : ZMod p, moment G a) =
    ∑ a : ZMod p, ∑ x : Vec4 p, ZMod.stdAddChar (eval G x*a) from rfl,sum_comm]
  simp_rw [Conic.line_orthogonal,valid]
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem prime (h : G.reg p) : p^3 ≤ 2 * count G p := by
  let s := (univ : Finset (ZMod p)).erase 0
  have u : ‖∑ a ∈ s, moment G a‖ ≤ (p:ℝ) * p^2 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun a ha =>
      bound h (mem_erase.mp ha).1)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (card_le_univ s).trans_eq (ZMod.card p)
  have v : ∑ a ∈ s, moment G a = ((count G p:ℂ)*p)-(p:ℂ)^4 := by
    rw [←total,←zeroth G,eq_sub_iff_add_eq]
    exact sum_erase_add _ _ (mem_univ _)
  rw [v,←Complex.ofReal_natCast,←Complex.ofReal_natCast p,←Complex.ofReal_mul,
    ←Complex.ofReal_pow,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at u
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  suffices (p:ℝ)^3 ≤ 2 * count G p by exact_mod_cast this
  apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ) by linarith)
  linarith [neg_le_abs ((count G p:ℝ)*p-(p:ℝ)^4),mul_le_mul_of_nonneg_right hp
    (by positivity : (0:ℝ) ≤ (p:ℝ)^3)]

#print axioms prime
end
end FourSelmer.Arc.Census

module

public import VisibilityTwins.Periods
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar

@[expose] public section

/-! Prime conditions and quadratic reciprocity for signed inputs. -/

namespace VisibilityTwins

def normForm (U V : ℤ) := U^2 + 4*(-199290)*U*V + 16*9930136905*V^2

theorem complete_square (U V : ℤ) :
    normForm U V = (U - 398580*V)^2 + 195*(288*V)^2 := by
  unfold normForm
  ring

/-- The hypotheses of (4), with the distinctness specified immediately below it. -/
structure Input where
  U : ℤ
  V : ℤ
  q : ℕ
  Uprog : ∃ x : ℤ, U = 19 + 400920*x
  Vprog : ∃ y : ℤ, V = 11 + 400920*y
  pos : 0 < U*V
  eqn : (q : ℤ) = normForm U V
  primeU : U.natAbs.Prime
  primeV : V.natAbs.Prime
  primeQ : q.Prime
  uv : U.natAbs ≠ V.natAbs
  uq : U.natAbs ≠ q
  vq : V.natAbs ≠ q

namespace Input

def u (i : Input) := i.U.natAbs
def v (i : Input) := i.V.natAbs
def D (i : Input) : ℤ := i.U*i.V*i.q

instance (i : Input) : Fact i.u.Prime := ⟨i.primeU⟩
instance (i : Input) : Fact i.v.Prime := ⟨i.primeV⟩
instance (i : Input) : Fact i.q.Prime := ⟨i.primeQ⟩
local instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

variable (i : Input)

theorem UV_eq : i.U * i.V = (i.u : ℤ) * i.v := by
  rw [u, v, ← Int.natCast_mul, ← Int.natAbs_mul, Int.natAbs_of_nonneg i.pos.le]

theorem D_pos : 0 < i.D := mul_pos i.pos (by exact_mod_cast i.primeQ.pos)

theorem q_gt : 3120 < i.q := by
  have he := i.eqn.trans (complete_square i.U i.V)
  have hv : i.V ≠ 0 := (Int.natAbs_pos.mp i.primeV.pos)
  have hv' : 1 ≤ i.V ^ 2 := by
    have h : 0 < i.V ^ 2 := sq_pos_of_ne_zero hv
    omega
  have : 3120 < (i.q : ℤ) := by nlinarith [sq_nonneg (i.U - 398580*i.V)]
  omega

theorem q_residues : i.q % 24 = 1 ∧ i.q % 5 = 1 ∧ i.q % 13 = 10 ∧ i.q % 65 = 36 := by
  obtain ⟨x,hx⟩ := i.Uprog
  obtain ⟨y,hy⟩ := i.Vprog
  have he := i.eqn
  rw [hx, hy, normForm] at he
  have e : (i.q : ZMod 1560) = 361 := by
    have := congrArg (fun a : ℤ => (a : ZMod 1560)) he
    push_cast at this
    rw [this]
    reduce_mod_char
  have : i.q % 1560 = 361 := by rw [← ZMod.val_natCast, e]; decide
  omega

theorem D_residues : i.D % 24 = 17 ∧ i.D % 257 = (19*33)^2 % 257 := by
  obtain ⟨x,hx⟩ := i.Uprog
  obtain ⟨y,hy⟩ := i.Vprog
  have e : (i.D : ZMod 6168) = 2489 := by
    unfold D
    rw [i.eqn, hx, hy, normForm]
    push_cast
    reduce_mod_char
  have h := ZMod.val_intCast (n:=6168) i.D
  rw [e] at h
  have h1 : i.D % 6168 = 2489 := h.symm
  omega

theorem u_odd : i.u ≠ 2 := by
  obtain ⟨x,h⟩ := i.Uprog
  unfold u
  omega

theorem v_odd : i.v ≠ 2 := by
  obtain ⟨y,h⟩ := i.Vprog
  unfold v
  omega

lemma legendre_congr {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (he : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  unfold legendreSym
  rw [he]

lemma reciprocity_abs {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (hl : l % 4 = 1) (hp : p ≠ 2) (n : ℤ) (hn : n.natAbs = p)
    (hneg : legendreSym l (-1) = 1) :
    legendreSym p l = legendreSym l n := by
  rw [legendreSym.quadratic_reciprocity_one_mod_four hl hp]
  rcases Int.natAbs_eq_iff.mp hn with e|e
  · rw [e]
  · rw [e, neg_eq_neg_one_mul, legendreSym.mul, hneg, one_mul]

lemma legendre65 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (n : ℤ)
    (hn : n.natAbs = p) (k x : ℤ) (he : n = k + 400920*x) :
    legendreSym p 65 = legendreSym 5 k * legendreSym 13 k := by
  have e5 := reciprocity_abs (l:=5) (by decide) hp n hn (by norm_num)
  have e13 := reciprocity_abs (l:=13) (by decide) hp n hn (by norm_num)
  rw [show (65:ℤ) = (↑(5:ℕ) : ℤ) * ↑(13:ℕ) by decide, legendreSym.mul, e5, e13]
  congr 1 <;> apply legendre_congr <;> rw [he] <;> push_cast <;> reduce_mod_char

theorem inert_u : legendreSym i.u 65 = -1 := by
  obtain ⟨x,h⟩ := i.Uprog
  rw [legendre65 i.u_odd i.U rfl 19 x h]
  norm_num

theorem inert_v : legendreSym i.v 65 = -1 := by
  obtain ⟨y,h⟩ := i.Vprog
  rw [legendre65 i.v_odd i.V rfl 11 y h]
  norm_num

theorem at257 : legendreSym i.u 257 = -1 := by
  obtain ⟨x,h⟩ := i.Uprog
  have h' := reciprocity_abs (l:=257) (by decide) i.u_odd i.U rfl (by norm_num)
  have e : (i.U : ZMod 257) = ((19:ℤ) : ZMod 257) := by
    rw [h]; push_cast; reduce_mod_char
  rw [show (257:ℤ) = ↑(257:ℕ) by decide, h', legendre_congr e]
  norm_num


theorem UV_square : IsSquare ((i.U : ZMod i.q) * i.V) := by
  have qu : (i.q : ZMod i.u) ≠ 0 :=
    fun e => i.uq ((Nat.prime_dvd_prime_iff_eq i.primeU i.primeQ).mp
      ((ZMod.natCast_eq_zero_iff ..).mp e))
  have qv : (i.q : ZMod i.v) ≠ 0 :=
    fun e => i.vq ((Nat.prime_dvd_prime_iff_eq i.primeV i.primeQ).mp
      ((ZMod.natCast_eq_zero_iff ..).mp e))
  have hu0 : (i.U : ZMod i.u) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rcases Int.natAbs_eq_iff.mp (show i.U.natAbs = i.u from rfl) with h | h
    · nth_rw 1 [h]
    · nth_rw 1 [h]; exact dvd_neg.mpr (dvd_refl _)
  have hv0 : (i.V : ZMod i.v) = 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    rcases Int.natAbs_eq_iff.mp (show i.V.natAbs = i.v from rfl) with h | h
    · nth_rw 1 [h]
    · nth_rw 1 [h]; exact dvd_neg.mpr (dvd_refl _)
  have eu : ((i.q : ℤ) : ZMod i.u) = (((12*257*i.V)^2*65*257:ℤ) : ZMod i.u) := by
    rw [i.eqn, normForm]
    push_cast
    rw [hu0]
    ring
  have ev : ((i.q : ℤ) : ZMod i.v) = ((i.U^2 : ℤ) : ZMod i.v) := by
    rw [i.eqn, normForm]
    push_cast
    rw [hv0]
    ring
  have h1 : ((12*257*i.V : ℤ) : ZMod i.u) ≠ 0 := by
    intro e
    apply qu
    rw [← Int.cast_natCast, eu, Int.cast_mul, Int.cast_mul, Int.cast_pow, e]
    ring
  have h2 : (i.U : ZMod i.v) ≠ 0 := by
    intro e
    apply qv
    rw [← Int.cast_natCast, ev, Int.cast_pow, e]
    ring
  have h4 : i.q % 4 = 1 := by have := i.q_residues.1; omega
  have eq : legendreSym i.q (i.U*i.V) = 1 := by
    rw [i.UV_eq, legendreSym.mul,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 i.u_odd,
      ← legendreSym.quadratic_reciprocity_one_mod_four h4 i.v_odd,
      legendre_congr eu, legendre_congr ev, legendreSym.mul, legendreSym.mul,
      legendreSym.sq_one' i.u h1, i.inert_u, i.at257, legendreSym.sq_one' i.v h2]
    norm_num
  have hn : ((i.U*i.V : ℤ) : ZMod i.q) ≠ 0 := fun e => by
    have hz := (legendreSym.eq_zero_iff _ _).mpr e; omega
  simpa only [Int.cast_mul] using (legendreSym.eq_one_iff i.q hn).mp eq

theorem split_obstruction (s : ZMod i.q) (hs : s^2 = 65) :
    ¬ IsSquare ((i.U : ZMod i.q) * i.V * (25350 + 390*s)) := by
  obtain ⟨h24,h5,h13,_⟩ := i.q_residues
  have ha := Periods.gamma_nonsquare i.q_gt h24 h5 h13 s hs
  have hn : ((i.U : ZMod i.q) * i.V) ≠ 0 := by
    rw [← Int.cast_mul, i.UV_eq, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    apply mul_ne_zero
    · intro e
      exact i.uq ((Nat.prime_dvd_prime_iff_eq i.primeQ i.primeU).mp
        ((ZMod.natCast_eq_zero_iff ..).mp e)).symm
    · intro e
      exact i.vq ((Nat.prime_dvd_prime_iff_eq i.primeQ i.primeV).mp
        ((ZMod.natCast_eq_zero_iff ..).mp e)).symm
  intro h
  have e := (i.UV_square.inv).mul h
  rw [inv_mul_cancel_left₀ hn] at e
  exact ha e

end Input
end VisibilityTwins

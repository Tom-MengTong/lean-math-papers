module

public import VisibilityTwins.Hessian

@[expose] public section

/-! The additive three-torsion isomorphism, including the zero and vertical
cases, constructed directly from the two affine group laws. -/
namespace VisibilityTwins
open WeierstrassCurve Affine
open Affine.Point (some some_ne_zero X_eq_iff)

def threeKernel (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {P | (3:ℕ) • P = 0}
  zero_mem' := smul_zero 3
  add_mem' := fun {x y} hx hy => by
    change (3:ℕ) • (x+y) = 0
    rw [smul_add, show (3:ℕ) • x = 0 from hx, show (3:ℕ) • y = 0 from hy, zero_add]
  neg_mem' := fun {x} hx => by
    change (3:ℕ) • (-x) = 0
    rw [smul_neg, show (3:ℕ) • x = 0 from hx, neg_zero]

namespace Hessian

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] {D : K}

def send (hD : D ≠ 0) : (P : (E D).Point) → (3:ℕ) • P = 0 → (Aux D).Point
  | .zero, _ => 0
  | .some x y h, hp => .some (X D x) (Y D x y)
    ((Hessian.nonsingular_iff hD ((triple_some h).mp hp)).mpr h)

lemma send_three (hD : D ≠ 0) {P : (E D).Point} (hp : (3:ℕ) • P = 0) :
    (3:ℕ) • send hD P hp = 0 := by
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have e := (triple_some h).mp hp
    exact (triple_some _).mpr ((psi_iff hD (z_ne hD e)).mpr e)

lemma send_neg (hD : D ≠ 0) {P : (E D).Point} (hp : (3:ℕ) • P = 0)
    (hn : (3:ℕ) • (-P) = 0) : send hD (-P) hn = -send hD P hp := by
  cases P with
  | zero => rfl
  | some x y h =>
    refine (some.injEq ..).mpr ⟨rfl,?_⟩
    rw [E,Aux,negY_eq,negY_eq]
    simp [Y,neg_div]

lemma distinct_of_add {G : Type*} [AddCommGroup G] {P Q R : G}
    (hp : (3:ℕ) • P = 0) (hq : Q ≠ 0) (he : P ≠ Q) (hr : P+Q = R) :
    ¬(R = P ∨ R = -P) := by
  rintro (h|h)
  · exact hq (add_left_cancel ((hr.trans h).trans (add_zero P).symm))
  · exact he (add_left_cancel (((triple_iff P).mp hp).trans (hr.trans h).symm))

lemma send_add_distinct (hD : D ≠ 0) {x y u v r s : K}
    {h : (E D).Nonsingular x y} {g : (E D).Nonsingular u v}
    {f : (E D).Nonsingular r s}
    (hp : (3:ℕ) • some x y h = 0) (hq : (3:ℕ) • some u v g = 0)
    (hr : (3:ℕ) • some r s f = 0) (hx : x ≠ u)
    (he : some x y h + some u v g = some r s f) :
    send hD (some x y h) hp + send hD (some u v g) hq = send hD (some r s f) hr := by
  have hne : some x y h ≠ some u v g := fun e => hx (some.inj e).1
  have h1 : r ≠ x := mt X_eq_iff.mp (distinct_of_add hp (some_ne_zero g) hne he)
  have h2 : r ≠ u := mt X_eq_iff.mp (distinct_of_add hq (some_ne_zero h) hne.symm
    ((add_comm ..).trans he))
  have tx := z_ne hD ((triple_some h).mp hp)
  have tu := z_ne hD ((triple_some g).mp hq)
  have tr := z_ne hD ((triple_some f).mp hr)
  exact Chord.add_of_aligned (X_ne hD tx tu hx) (X_ne hD tr tx h1) (X_ne hD tr tu h2)
    (aligned_map tx tu tr (Chord.aligned_of_add hx he))

lemma send_add (hD : D ≠ 0) {P Q : (E D).Point}
    (hp : (3:ℕ) • P = 0) (hq : (3:ℕ) • Q = 0) (hr : (3:ℕ) • (P+Q) = 0) :
    send hD P hp + send hD Q hq = send hD (P+Q) hr := by
  by_cases h1 : P = Q
  · subst Q
    rw [(triple_iff _).mp (send_three hD hp)]
    have hn : (3:ℕ) • (-P) = 0 := by rw [smul_neg,hp,neg_zero]
    rw [← send_neg hD hp hn]
    congr 1
    exact ((triple_iff _).mp hp).symm
  by_cases h2 : P = -Q
  · subst P
    rw [send_neg hD hq hp, neg_add_cancel]
    have hz : (3:ℕ) • (0 : (E D).Point) = 0 := smul_zero _
    change send hD 0 hz = _
    congr 1
    exact (neg_add_cancel Q).symm
  cases P with
  | zero =>
    rw [show send hD .zero hp = 0 by rfl, zero_add]
    congr 1
  | some x y h =>
    cases Q with
    | zero =>
      rw [show send hD .zero hq = 0 by rfl, add_zero]
      congr 1
    | some u v g =>
      have hx : x ≠ u := mt X_eq_iff.mp (not_or.mpr ⟨h1,h2⟩)
      generalize he : some x y h + some u v g = R at *
      cases R with
      | zero => exact (h2 (add_eq_zero_iff_eq_neg.mp he)).elim
      | some r s f => exact send_add_distinct hD hp hq hr hx he

lemma send_injective (hD : D ≠ 0) {P Q : (E D).Point}
    (hp : (3:ℕ) • P = 0) (hq : (3:ℕ) • Q = 0)
    (he : send hD P hp = send hD Q hq) : P = Q := by
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some u v g => exact (some_ne_zero _ he.symm).elim
  | some x y h =>
    cases Q with
    | zero => exact (some_ne_zero _ he).elim
    | some u v g =>
      have h1 := z_ne hD ((triple_some h).mp hp)
      have h2 := z_ne hD ((triple_some g).mp hq)
      obtain ⟨ex,ey⟩ := some.inj he
      have hx : x = u := by_contra fun hxu => X_ne hD h1 h2 hxu ex
      subst u
      exact (some.injEq ..).mpr ⟨rfl,Y_inj hD h1 ey⟩

lemma send_surjective (hD : D ≠ 0) {Q : (Aux D).Point} (hq : (3:ℕ) • Q = 0) :
    ∃ P : (E D).Point, ∃ hp : (3:ℕ) • P = 0, send hD P hp = Q := by
  cases Q with
  | zero => exact ⟨0,smul_zero _,rfl⟩
  | some u v g =>
    obtain ⟨x,y,hp,ex,ey⟩ := preimage hD ((triple_some g).mp hq) v
    subst u v
    have h := (Hessian.nonsingular_iff hD hp).mp g
    exact ⟨some x y h, (triple_some h).mpr hp, rfl⟩

/-- The isomorphism (11) on actual points killed by three. -/
noncomputable def threeEquiv (hD : D ≠ 0) :
    threeKernel (E D).Point ≃+ threeKernel (Aux D).Point where
  toFun P := ⟨send hD P.val P.property, send_three hD P.property⟩
  map_add' P Q := Subtype.ext (send_add hD P.property Q.property
    ((threeKernel _).add_mem P.property Q.property)).symm
  invFun Q := ⟨(send_surjective hD Q.property).choose,
    (send_surjective hD Q.property).choose_spec.choose⟩
  left_inv P := by
    let Q := send hD P.val P.property
    have hq : (3:ℕ) • Q = 0 := send_three hD P.property
    exact Subtype.ext (send_injective hD (send_surjective hD hq).choose_spec.choose P.property
      (send_surjective hD hq).choose_spec.choose_spec)
  right_inv Q := Subtype.ext (send_surjective hD Q.property).choose_spec.choose_spec

end Hessian
end VisibilityTwins

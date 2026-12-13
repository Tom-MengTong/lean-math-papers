module

public import VisibilityTwins.Primes

@[expose] public section

/-! Local products for the ellipse. -/
namespace VisibilityTwins.Densities

variable {K : Type*} [Field K]

def value (u v : K) := u*v*((u-398580*v)^2+195*(288*v)^2)

def good (x : K × K) := value (19+400920*x.1) (11+400920*x.2) ≠ 0

theorem fixed (h : (400920 : K) = 0) (x : K × K) : good x := by
  intro he
  unfold value at he
  rw [h,zero_mul,zero_mul,add_zero,add_zero] at he
  have e : (19:K)*11*((19-398580*11)^2+195*(288*11)^2)*313889 -
      400920*3145730304897440 = 1 := by ring
  rw [he,h,zero_mul,zero_mul,sub_zero] at e
  exact zero_ne_one e

lemma unit288 (h : (400920:K) ≠ 0) : (288:K) ≠ 0 := by
  intro e
  apply pow_ne_zero 2 h
  rw [show (400920:K)^2=288*558114050 by ring,e,zero_mul]

/-- The affine change used at the unramified primes. -/
def change (h : (400920:K) ≠ 0) : {x : K × K // good x} ≃
    {x : K × K // value x.1 x.2 ≠ 0} where
  toFun x := ⟨(19+400920*x.val.1,11+400920*x.val.2),x.property⟩
  invFun x := ⟨((x.val.1-19)/400920,(x.val.2-11)/400920), by
    simpa [good, mul_div_cancel₀ _ h] using x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> simp [h]
  right_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> simp [mul_div_cancel₀ _ h]

def allowed (t : K) := t^2 ≠ -195 ∧ 288*t+398580 ≠ 0

lemma normal (u v t : K) (hv : v ≠ 0) (h : (288:K) ≠ 0)
    (he : u = (288*t+398580)*v) :
    value u v ≠ 0 ↔ allowed t := by
  subst u
  have e : value ((288*t+398580)*v) v =
      (288*t+398580)*v^4*288^2*(t^2+195) := by unfold value; ring
  rw [e,allowed,← sub_neg_eq_add (t^2)]
  simp [h,hv, and_comm,← eq_neg_iff_add_eq_zero]

def slopes (h : (400920:K) ≠ 0) : {x : K × K // value x.1 x.2 ≠ 0} ≃
    {t : K // allowed t} × {v : K // v ≠ 0} where
  toFun x := by
    have hv : x.val.2 ≠ 0 := by
      intro e
      apply x.property
      simp [value,e]
    let t := (x.val.1/x.val.2-398580)/288
    have he : x.val.1 = (288*t+398580)*x.val.2 := by
      unfold t
      rw [mul_div_cancel₀ _ (unit288 h),sub_add_cancel,div_mul_cancel₀ _ hv]
    exact (⟨t,(normal _ _ _ hv (unit288 h) he).mp x.property⟩,⟨_,hv⟩)
  invFun x := ⟨((288*x.1.val+398580)*x.2.val,x.2.val),
    (normal _ _ _ x.2.property (unit288 h) rfl).mpr x.1.property⟩
  left_inv x := by
    have hv : x.val.2 ≠ 0 := by
      intro e
      apply x.property
      simp [value,e]
    apply Subtype.ext
    apply Prod.ext
    · simp [mul_div_cancel₀ _ (unit288 h),div_mul_cancel₀ _ hv]
    · rfl
  right_inv x := by
    apply Prod.ext
    · apply Subtype.ext
      simp [mul_div_cancel_right₀ _ x.2.property, unit288 h]
    · rfl

lemma separate (h : (400920:K) ≠ 0) : ((-398580 : K)/288)^2 ≠ -195 := by
  intro e
  apply pow_ne_zero 3 h
  have hn := unit288 h
  rw [div_pow,div_eq_iff (pow_ne_zero 2 hn)] at e
  linear_combination 405600 * e

variable {p : ℕ} [Fact p.Prime]

open Finset

open scoped Classical in
theorem slope_count (hp : p ≠ 2) (h : (400920:ZMod p) ≠ 0) :
    (Fintype.card {t : ZMod p // allowed t}:ℤ) = p-2-legendreSym p (-195) := by
  let roots := {x : ZMod p | x^2 = -195}.toFinset
  let bad := insert ((-398580 : ZMod p)/288) roots
  have hi : (-398580 : ZMod p)/288 ∉ roots := by simpa [roots] using separate h
  have hr : (roots.card:ℤ) = legendreSym p (-195) + 1 := by
    simpa [roots] using legendreSym.card_sqrts p hp (-195)
  have he : ∀ x : ZMod p, x ∈ bad ↔ ¬ allowed x := by
    intro x
    have hl : x = -398580/288 ↔ 288*x+398580 = 0 := by
      rw [eq_div_iff (unit288 h),mul_comm,← eq_neg_iff_add_eq_zero]
    simp only [bad,mem_insert,roots,Set.mem_toFinset,Set.mem_ofPred_eq,hl,allowed]
    tauto
  have hb : Fintype.card {t : ZMod p // ¬ allowed t} = bad.card := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp [he]
  rw [Fintype.card_subtype_compl,ZMod.card] at hb
  have hc : bad.card = roots.card + 1 := card_insert_of_notMem hi
  have hle : Fintype.card {t : ZMod p // allowed t} ≤ p := by
    apply le_trans _ (ZMod.card p).le
    exact Fintype.card_subtype_le _
  omega

open scoped Classical in
theorem count (hp : ¬p ∣ 400920) :
    (Fintype.card {x : ZMod p × ZMod p // good x}:ℤ) =
      (p-1:ℤ)*(p-2-legendreSym p (-195)) := by
  have h : (400920:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 400920 p).mp hp)
  have hp2 : p ≠ 2 := by rintro rfl; exact hp (by decide)
  have hc : Fintype.card {v : ZMod p // v ≠ 0} = p-1 := by
    simp [ZMod.card]
  rw [Fintype.card_congr ((change h).trans (slopes h)), Fintype.card_prod, hc,
    Nat.cast_mul,slope_count hp2 h,Nat.cast_sub (Fact.out : p.Prime).one_le,Nat.cast_one,mul_comm]

theorem count_bad (hp : p ∣ 400920) (x : ZMod p × ZMod p) : good x := by
  apply fixed
  simpa using (ZMod.natCast_eq_zero_iff 400920 p).mpr hp

end VisibilityTwins.Densities

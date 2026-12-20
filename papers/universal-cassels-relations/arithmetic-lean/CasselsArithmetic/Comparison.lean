module

public import CasselsArithmetic.Kummer
public import CasselsArithmetic.Support

@[expose] public section
/-! Comparison with actual projected Kummer values at the split primes.
We test the two indicated points, with the point chosen by the exponent.
There is no local image exhaustion hypothesis in the equivalence. -/
namespace CasselsRelations.Arith
open WeierstrassCurve TauCeti Primes CasselsRelations.Frame Classical
noncomputable section

theorem value_eq_square {K : Type} [Field K] [CharZero K] (u v : Kˣ) :
    value u = value v ↔ IsSquare ((u : K) * v) := by
  let f := TauCeti.kummerMap K 2 (two_unit K)
  have e : value u = value v ↔ f u = f v :=
    ⟨fun h => congrArg Multiplicative.ofAdd h,fun h => congrArg Multiplicative.toAdd h⟩
  have vv : f v * f v = 1 := by
    rw [← map_mul]
    exact (kummerMap_eq_one_iff (two_unit K) _).mpr ⟨v,sq v⟩
  rw [e,← mul_left_inj (f v),vv,← map_mul]
  change TauCeti.kummerMap K 2 _ (u*v) = 1 ↔ _
  rw [kummerMap_eq_one_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,by rw [← Units.val_mul,← hb,Units.val_pow_eq_pow_val,sq]⟩
  · rintro ⟨b,hb⟩
    have ne : b ≠ 0 := by
      intro h
      exact mul_ne_zero u.ne_zero v.ne_zero (hb.trans (by simp [h]))
    exact ⟨Units.mk0 b ne,Units.ext (by simpa [sq] using hb.symm)⟩

theorem test_values {K : Type} [Field K] [CharZero K] (x : K) (ne : x ≠ 0)
    (bit : F) (z : K) (t : ScalarH K)
    (ht : ∃ v : Kˣ, (v:K) = z ∧ t = value v) :
    (∃ u : Kˣ, (u:K) = x ∧ value u = if bit = 0 then 0 else t) ↔
      IsSquare (x * if bit = 0 then 1 else z) := by
  obtain ⟨v,rfl,rfl⟩ := ht
  have one : value (1 : Kˣ) = 0 := by simp [value]
  by_cases h : bit = 0
  · simp only [h,ite_true,← one]
    constructor
    · rintro ⟨u,rfl,e⟩
      exact (value_eq_square u 1).mp e
    · exact fun s => ⟨Units.mk0 x ne,rfl,(value_eq_square _ 1).mpr s⟩
  · simp only [h,ite_false]
    constructor
    · rintro ⟨u,rfl,e⟩
      exact (value_eq_square u v).mp e
    · exact fun s => ⟨Units.mk0 x ne,rfl,(value_eq_square _ v).mpr s⟩

variable {r : Row} {D : ℕ} {J : Type} [Fintype J] {q g : J → ℕ}

/-- Compare a representative with the identity or the displayed
nonzero-root point, over the completion at each split prime. -/
def pointTests (h : Good r D) (q : J → ℕ) (w : J → F) (a c : F) : Prop :=
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  ∀ (i : J) [Fact (q i).Prime] (u : ℤ_[q i]) (hu : u^2 = 5),
    let e : (u : ℚ_[q i])^2 = 5 := by
      rw [← PadicInt.coe_pow,hu]
      simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := q i) 5
    ∃ v : ℚ_[q i]ˣ, (v : ℚ_[q i]) = scalar q a 0 w ∧
      value v = if w i = 0 then 0 else
        if c = 0 then project (pointAt (target_root r D _ e))
        else project (pointAt (source_root r D _ e))

theorem pointTests_iff (h : Good r D) (s : SplitData D q g) (w : J → F) (a c : F) :
    pointTests h q w a c ↔ passes D q w a c := by
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := h.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := h.elliptic.2
  unfold pointTests passes
  refine forall_congr' fun i => forall_congr' fun inst => forall_congr' fun u => ?_
  let _ : Fact (q i).Prime := inst
  apply forall_congr'
  intro hu
  have e : (u : ℚ_[q i])^2 = 5 := by
    rw [← PadicInt.coe_pow,hu]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := q i) 5
  have ne : (scalar q a 0 w : ℚ_[q i]) ≠ 0 := by
    have m := s.magnitude w
    rcases binary a with rfl|rfl <;> simp [scalar,sign,m.ne']
  unfold localTest
  apply test_values _ ne
  rcases binary c with rfl|rfl
  · simpa [sign] using (h.split_projection e).2
  · simpa [sign] using (h.split_projection e).1

end
end CasselsRelations.Arith

module

public import CasselsArithmetic.SmallPlaceCancel
public import CasselsArithmetic.SplitFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace SmallPlace
open Mixed
open Primes CasselsRelations.Frame
variable {r : Row} {D : ℕ} {g : Closure}
    [(Xcurve r D).IsElliptic]
    (h : Good r D) (hg : g^2 = 5)
local notation "G" => AbsoluteGaloisGroup ℚ

open Delta
local notation "U" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 2
local notation "V" => WeierstrassCurve.TorsionCoeff (Xcurve r D) 8

variable {I : Type} [Fintype I] {b : I → Row} [∀ i, (Xcurve (b i) D).IsElliptic]
    (w : ∀ i, Good (b i) D) (M : Eight (rows h h hg)) (L : ∀ i, Eight (rows h (w i) hg))
    (ev : Even (Fintype.card I)) {a : ℤ} (j : (∏ i, (b i).N) = a^2)

local notation "B" => sumGap h hg w M L
local notation "P" => globalLabel h hg
local notation "T₀" => T r D

variable {K : Type} [Field K] [CharZero K]
    (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure K)
local notation "A" => Xcurve r D
local notation "X" => ((Xcurve r D)⁄K)
local notation "π" => WeierstrassCurve.torsionCoeffBaseChange (Xcurve r D) τ 2
local notation "H" => AbsoluteGaloisGroup K
local notation "Z" => Z1 (AbsoluteGaloisGroup K) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄K) 2)

open LocalEight
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

include h in
theorem real_second {u : ℝ} (e : u^2 = 5) :
    ∃ v : ℝˣ, (v:ℝ) < 0 ∧ readP r D e (Twist.mark r D ℝ) = value v := by
  unfold Twist.mark localT readP ordMap
  rw [tests,explicitCoeff1_twoTorsionCharacter_kummerMap]
  have n : 0 < targetX r D u := by
    have m := (h.roots_ne e).2
    apply lt_of_le_of_ne _ m.symm
    rw [target_factor r D u e]
    have p : 0 < 10 + 2*u := by nlinarith [sq_nonneg (u+5)]
    positivity
  refine ⟨_,?_,rfl⟩
  rw [coe_twoDescentUnit_some_of_ne _ _ _ _ n.ne,zero_sub]
  exact neg_neg_of_pos n

include h in
theorem real_mark {z : XH r D ℝ} (hx : z ∈ (ordMap (Xcurve r D) ℝ).range) :
    z = 0 ∨ z = Twist.mark r D ℝ := by
  have e : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have p := (real_image h z).mp hx
  obtain ⟨v,n,b₀⟩ := real_second h e
  obtain ⟨u,l⟩ := kummerMap_surjective (two_unit ℝ) (.ofAdd (readP r D e z))
  have a : readP r D e z = value u := (congrArg Multiplicative.toAdd l).symm
  rcases le_total 0 (u:ℝ) with i|i
  · left
    apply read_ext h e
    · exact p.trans (map_zero _).symm
    rw [map_zero,a,← show value (1:ℝˣ) = 0 by simp [value],value_eq_square,Units.val_one,mul_one]
    exact real_square i
  right
  apply read_ext h e
  · exact p.trans ((real_image h _).mp ⟨_,rfl⟩).symm
  rw [a,b₀,value_eq_square]
  exact real_square (mul_nonneg_of_nonpos_of_nonpos i n.le)

include M L ev j in
theorem real_J {J : Type} [Fintype J] {o : Old J}
    (cert : ∀ i, Certified (b i) o.d) (cov : ∀ i, covered o (b i))
    (ι : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℝ)
    {x y : Z1 (AbsoluteGaloisGroup ℝ) (WeierstrassCurve.TorsionCoeff ((Xcurve r D)⁄ℝ) 2)}
    {c : I → Br ℝ} (known : Known h hg w ι x y c)
    (hx : H1pi _ _ x ∈ (ordMap (Xcurve r D) ℝ).range) : ∑ i, c i = 0 :=
  middle h hg w M L ev j ι cert cov (real_square (by norm_num))
    (fun _ => real_square (Nat.cast_nonneg _)) known (real_mark h hx)

end SmallPlace
end
end CasselsRelations.Arith

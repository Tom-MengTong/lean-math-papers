import NUIso
open Filter Topology FourSelmer.Pure FourSelmer.Natural
open FourSelmer.Sample FourSelmer.Walk FourSelmer.Sieve FourSelmer.Change FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Compare
local notation "q" => ((2:ℝ)⁻¹)

/-- The parameters of the integer family and the actual isomorphism tests.
The two citations are separate from the compatibility of the groups. -/
structure Data (X : ℤ → Row) (g : ℤ → Path) (B : ℕ) (b : Parity) (c : ℝ) : Prop where
  old : Level B
  descending : ∀ k, k ≠ 0 → Antitone (g k)
  twist : TwistInvariant g
  pos : 0 < c
  smith : Inputs B b g c
  path : Matched X g

structure Outcome (X : ℤ → Row) (sf : Bool) (H m : ℕ) (C t : ℝ) : Prop where
  occurs : (draws X sf H m).Nonempty
  types : ∀ d ∈ draws X sf H m, ∃! k, k ≤ m ∧
    Nonempty ((X d).S₄ ≃+ GroupType.shape (2+2*k) (m-k))
  estimate : variation (groupLaw X sf H m) (predict m) ≤ 16*risk m (C*speed t H)
  elementary : q^(m^2)/64 ≤ elementaryRate X sf H m ∧ elementaryRate X sf H m ≤ 17*q^(m^2)
  relative : |elementaryRate X sf H m / predict m {m}-1| ≤ 512*C*speed (t/2) H
  profile : 2 ≤ m → q^m/160 ≤ variation (groupLaw X sf H m) limitLaw ∧
      variation (groupLaw X sf H m) limitLaw ≤ 129*q^m
  comparison : 10 ≤ m →
    ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {A z : ℝ} {h : ℕ},
      (∀ i, 0 ≤ a i) → Result A h m a x z →
        0 ≤ 1-variation (whole X sf H m) (sparseType m a x) ∧
        1-variation (whole X sf H m) (sparseType m a x) ≤
          48*tiny m+16*risk m (C*speed t H)+2*cap A*scale h

variable {X : ℤ → Row} {g : ℤ → Path} {B : ℕ} {b : Parity} {c : ℝ}
    (D : Data X g B b c)
include D

theorem Data.first (sf : Bool) : Approx (ranks sf g) (Change.loss B+2) (c/2/2) :=
  first_two D.old D.descending D.twist D.pos D.smith sf

theorem Data.fibres (sf : Bool) :
    ∀ᶠ H : ℕ in atTop, ∀ m, allowed (c/2/2) H m → Outcome X sf H m (Change.loss B+2) (c/2/2) := by
  have A := D.first sf
  have p := half_pos (half_pos D.pos)
  have u : 0 ≤ Change.loss B+2 := add_nonneg (Change.loss_pos B).le (by norm_num)
  filter_upwards [eventually_gt_atTop 0,A,growing p u A,profile_rate p u A] with H t h v z m r
  obtain ⟨l,e⟩ := v m r
  have k := group_eq D.path sf m t
  refine ⟨draws_pos D.path sf H m l.nonempty,fun _ w => draws_type D.path w,?_,?_,?_,?_,?_⟩
  · rw [←k]
    exact variation_le l.estimate
  · rw [elementary_eq D.path,←k]
    exact l.endpoint
  · rwa [elementary_eq D.path,←k]
  · rw [←k]
    exact z m r
  intro hm I _ a x A z h' ha d
  rw [same_distance,←byJ_eq D.path sf t]
  exact order_distance h l d ha hm

theorem Data.separation (sf : Bool) {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ L : ℕ, ∀ H h : ℕ, L ≤ H → L ≤ h →
    ∀ m, allowed (c/2/2) H m → centralOrder A h m →
    ∀ {I : Type} [Fintype I] {a : I → ℝ} {x : I → Row} {z : ℝ},
      (∀ i, 0 ≤ a i) → Result A h m a x z →
        0 ≤ 1-variation (whole X sf H m) (sparseType m a x) ∧
        1-variation (whole X sf H m) (sparseType m a x) < ε := by
  obtain ⟨L,v⟩ := separated (half_pos (half_pos D.pos))
    (add_nonneg (Change.loss_pos B).le (by norm_num)) (D.first sf) hA he
  refine ⟨L+1,?_⟩
  intro H h s t m r w I _ a x z u g'
  rw [same_distance,←byJ_eq D.path sf (show 0<H by omega)]
  exact v H h (by omega) (by omega) m r w u g'

#print axioms Data.fibres
#print axioms Data.separation
end FourSelmer.Compare

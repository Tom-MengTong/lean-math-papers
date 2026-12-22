import OGForms
import ORBoth

/-! One comparison proves all three statistical conclusions. -/
open Real Filter Finset FourSelmer.Fibers FourSelmer.Sample FourSelmer.Central
open FourSelmer.Gaussian
noncomputable section
namespace FourSelmer.Together

variable {J : Type} {S : Finset J} {x : J → Row} {t : J → ℕ}
  {h : ℕ} {A R d κ X : ℝ}

lemma weaker (H : Accurate R h) (le : R ≤ A) (W : LocalLaw A h S x t) :
    LocalLaw R h S x t := by
  have e : goal R ≤ goal A := Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.ceil_mono (pow_le_pow_left₀ H.nna le 2)))
  have v := saving_down H.pos e
  have q : Near h (mass S) (fun i => x i.val) (mass S) (fun i => t i.val)
      (saving h (goal R)) := fun f hf => (W.tests f hf).trans v
  exact ⟨H,W.card,W.actual,W.positive,q,W.tails.trans v,
    condition H (fun i => W.actual _ i.property) (fun i => by unfold mass;positivity)
      (normalized W.card) (fun i => W.positive _ i.property) q le_rfl (W.tails.trans v)⟩

structure Ready (R d X : ℝ) (h : ℕ) : Prop where
  hn : 0 ≤ d
  order : Accurate R h
  ranks : GivenRank.Setup R h
  secondary : Accurate (precision d) h
  region : Regime d X h

theorem ready (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) (hR : 0 ≤ R) (hd : 0 ≤ d) :
    ∀ᶠ X in atTop, Ready R d X (height κ X) := by
  have t := height_tends hk
  filter_upwards [t.eventually (accurate hR),t.eventually (GivenRank.setup R),
    t.eventually (accurate (precision_nn d)),regime hk hu d] with X a b c w
  exact ⟨hd,a,b,c,w⟩

structure Report (R d X : ℝ) (h : ℕ) (S : Finset J) (x : J → Row) (t : J → ℕ) : Prop where
  corollary : Corollary d X h S x
  orders : ∀ m, centralOrder R h m →
    Result R h m (mass S) (fun i => x i.val) (shiftedMain h m (mass S) (fun i => t i.val))
  ranks : ∀ m, centralOrder R h m →
    GivenRank.Law R h m (mass S) (fun i => x i.val) ∧
      |GivenRank.difference m (mass S) (fun i => x i.val)-Flip.rho/2| ≤ 14/h+2*cap R*scale h

theorem assemble (H : Ready R d X h) (W : LocalLaw (max R (precision d)) h S x t) :
    Report R d X h S x t := by
  have a := weaker H.order (le_max_left _ _) W
  have b := weaker H.secondary (le_max_right _ _) W
  exact ⟨on_sample H.hn H.region b,a.orders,fun _ hx => GivenRank.both H.ranks a hx⟩

#print axioms assemble
end FourSelmer.Together

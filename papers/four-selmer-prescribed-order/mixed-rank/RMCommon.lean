import RMPush
import MixedCode

/-! A local loss for every proposed value of the diagonal, without
conditioning on either mask or on any of the individual factor bits. -/
open Finset FourSelmer.NormGrid FourSelmer.Replace
namespace FourSelmer.Diag
noncomputable section
open scoped Classical

structure Entry (a : ℕ) where
  row : ZMod a → Prop
  col : ZMod a → Prop
  diag : ZMod a → Bit

def loss {a : ℕ} (e : Entry a) (t : Bit) (x : ZMod a) :=
  e.row x ∧ e.col x ∧ e.diag x ≠ t

def Rich {a : ℕ} [NeZero a] (e : Entry a) : Prop :=
  ∀ t, a ≤ 16*(univ.filter (loss e t)).card

lemma avoid (t : Bit) {z : ℂ} (hz : z*z = 1) :
    ∃ b : Bool, Place.bitOf (z * (if b then 1 else -1)) ≠ t := by
  by_contra! h
  have h1 := h true
  have h2 := h false
  simp only [ite_true,ite_false,Bool.false_eq_true,mul_one,mul_neg] at h1 h2
  have he := congrArg sgn (h1.trans h2.symm)
  rw [Place.of_square hz,Place.of_square (show (-z)*(-z) = 1 by simpa using hz)] at he
  have h0 : z = 0 := by linear_combination he / 2
  simp [h0] at hz

variable {a : ℕ} [Fact a.Prime]
def residue (e : Place.Point a) (L K : ZMod a) : Entry a where
  row x := chi a x = 1
  col x := chi a (L*x+K) = 1
  diag x := Place.variableTerm e (-L*x/K)

theorem rich (ha : 34 ≤ a) {L K : ZMod a} (hl : L ≠ 0) (hk : K ≠ 0)
    (hc : chi a L = 1) (hd : chi a K = 1) (hn : chi a (-1) = 1)
    (e : Place.Point a) (he : ‖(e.N:ℚ_[a])/a‖ = 1) :
    Rich (residue e L K) := by
  intro t
  have hz := Place.base_at e (by omega) he
  obtain ⟨b,hb⟩ := avoid t (chi_sq (Place.unit_red hz.unit))
  have sub : (seeds a b).image (orient L K) ⊆ univ.filter (loss (residue e L K) t) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨h1,h2,h3⟩ := good_at hl hk hc hd hn hx
    refine mem_filter.mpr ⟨mem_univ _,h1,h2,?_⟩
    change Place.variableTerm e (-L * orient L K x / K) ≠ t
    rw [Place.variableTerm,Place.diagonal,h3]
    exact hb
  have h := seeds_card ha b
  have hh := two hl hk (seeds a b)
  have := card_le_card sub
  omega

#print axioms rich
end
end FourSelmer.Diag

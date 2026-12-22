import PYTuple
import PYLevel

/-! The analytic input can be stated one local tuple at a time.
Finiteness, representation and uniformization are proved here. -/
noncomputable section
open Filter Finset FourSelmer.Twist FourSelmer.Walk FourSelmer.Sieve
open FourSelmer.Natural FourSelmer.Character FourSelmer.Fixed
namespace FourSelmer.Character

noncomputable def tuple_equiv {B : ℕ} (L : Level B) : Tuple B ≃ ↥(cells B) := by
  let j := Function.surjInv (tuple_surjective L.sf.ne_zero)
  have e : Function.RightInverse j (tuple B) := Function.surjInv_eq _
  let f : Tuple B → ↥(cells B) := fun t => ⟨label B (j t),(decode_char L _).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    exact (e x).symm.trans (((tuple_eq L _ _).mpr (congrArg Subtype.val h)).trans (e y))
  rintro ⟨i,h⟩
  obtain ⟨χ,u⟩ := hits L h
  exact ⟨tuple B χ,Subtype.ext (((tuple_eq L _ _).mp (e (tuple B χ))).trans u)⟩

end FourSelmer.Character

namespace FourSelmer.Smith
variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- Statement in terms of the limiting transition products, allowing
the exponent, threshold and parity to depend on the tuple. -/
def PerTuple (h : Good W) : Prop :=
  ∀ t : Tuple (Old.level W), ∃ (b : Bool) (c : ℝ), 0 < c ∧
    ∀ᶠ Y : ℕ in atTop,
      (∑' w : {w : Path // Antitone w},
        |empirical (Fixed.selected W h (Old.level W) t Y) (Character.profile W) w.val -
          weight (initial b.toNat) w.val|) ≤ speed c Y

set_option maxHeartbeats 420000 in
theorem uniform (h : Good W) : PerTuple W h ↔ AtBase W h := by
  let L := Old.allowed W
  let _ : Fintype (Tuple (Old.level W)) := Fintype.ofEquiv _ (tuple_equiv L).symm
  have n : (univ : Finset (Tuple (Old.level W))).Nonempty := ⟨tuple _ 0,mem_univ _⟩
  simp only [PerTuple,AtBase,FavoredLaw,OnCell,l1,branch_eq,weight_eq]
  constructor
  · intro e
    choose b c p q using e
    obtain ⟨v,_,m⟩ := exists_min_image _ c n
    refine ⟨c v,p v,fun t _ => ⟨b t,?_⟩⟩
    filter_upwards [q t] with Y g
    have a : speed (c t) Y ≤ speed (c v) Y := by
      unfold speed
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (m t (mem_univ t)) (Real.sqrt_nonneg _)))
    exact g.trans a
  rintro ⟨c,p,e⟩ t
  obtain ⟨b,q⟩ := e t (tuple_surjective L.sf.ne_zero t)
  exact ⟨b,c,p,q⟩

#print axioms FourSelmer.Character.tuple_equiv
#print axioms uniform
end FourSelmer.Smith

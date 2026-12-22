import PXRead
import NHCup
import NWFixed
import NXFamily

/-! All points of the intersection lift globally, since the
representatives of the diagonal are units outside the table. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical Filter TauCeti Module
open FourSelmer.Flip FourSelmer.Twist
namespace FourSelmer.Signed
open Patch Plane
variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {D : Flat W} {ρ : Places}
  {P : Finset Nat.Primes}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
local notation "A" => W.selmerGroup (L:=Loc) ρ 2

theorem Covers.onto (h : Covers D ρ P) (z : meet (U:=Box P) (diag P) (locals D ρ P)) :
    ∃ x : A, read D ρ P x.val = z.val := by
  obtain ⟨u,v⟩ := z.property
  obtain ⟨a,ha,ea⟩ := mem_diag.mp v.1
  obtain ⟨b,hb,eb⟩ := mem_diag.mp v.2
  let y := D.merge (value a) (value b)
  have i := D.coordinates (value a) (value b)
  have k : read D ρ P y = z.val :=
    (read_vec D ρ P _ a b i.1 i.2).trans (Prod.ext ea eb)
  refine ⟨⟨y,?_⟩,k⟩
  have m := (in_locals D ρ P y).mp (k.symm ▸ u)
  apply (W.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap (L:=Loc) ρ
    (two_unit ℚ)).mpr
  intro w
  cases w with
  | real => exact m none
  | finite p hp =>
    let q : Nat.Primes := ⟨p,hp⟩
    by_cases g : q ∈ P
    · exact m (some ⟨q,g⟩)
    let _ : Fact p.Prime := ⟨hp⟩
    exact good_unit D (ρ (fp q)) (h.2.1 q g) y a b i.1 i.2 (ha q g) (hb q g)

theorem Covers.card (h : Covers D ρ P) :
    Nat.card A = Nat.card (meet (U:=Box P) (diag P) (locals D ρ P)) := by
  let f : A → meet (U:=Box P) (diag P) (locals D ρ P) := fun x => ⟨_,h.mem x⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨fun x y i => h.inj (congrArg Subtype.val i),?_⟩)
  intro z
  obtain ⟨x,hx⟩ := h.onto z
  exact ⟨x,Subtype.ext hx⟩

def sizeTwo (X : WeierstrassCurve ℚ) := Nat.log 2 (Nat.card (Tower.S X 2))

theorem Covers.dimension (h : Covers D ρ P) :
    finrank F (meet (U:=Box P) (diag P) (locals D ρ P)) = sizeTwo W := by
  rw [sizeTwo,Completions.sel_loc W ρ,h.card,count_exp,Nat.log_pow (by decide : 1 < 2)]

theorem large (D : Flat W) (ρ : Places) :
    ∀ᶠ P : Finset Nat.Primes in atTop, Covers D ρ P := by
  let _ : Finite (W.selmerGroup (L:=Loc) ρ 2) := by
    rw [← Completions.sel_loc W ρ 2]
    exact Tower.finite W 2
  exact eventually_covers D ρ

#print axioms Covers.dimension
#print axioms large
end FourSelmer.Signed

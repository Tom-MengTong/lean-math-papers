import ITMarked

/-! Pulling the intrinsic evaluation back along any actual chart
recovers the supplied alternating form on the nose. -/
open Finset FourSelmer.Replace FourSelmer.Chart FourSelmer.NormGrid
open FourSelmer.Flip FourSelmer.Reduction
noncomputable section
attribute [-instance] DivisionRing.toRatAlgebra
attribute [local instance] instAlgebraRatReal_matrixFamily
attribute [local instance] FourSelmer.Tier.selModule
namespace FourSelmer.Pick

lemma order_radical {a b : ℕ} (B : Form a b) :
    Nat.card (radical B) = 2^Module.finrank F (LinearMap.ker B.val) := by
  have h (v : Space a b) : (∀ w, B.val v w = 0) ↔ v ∈ LinearMap.ker B.val :=
    ⟨fun f => LinearMap.ext f, fun e w => LinearMap.congr_fun (LinearMap.mem_ker.mp e) w⟩
  rw [radical,Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) h)]
  change Nat.card (LinearMap.ker B.val) = _
  rw [Module.natCard_eq_pow_finrank (K:=F), Nat.card_zmod]

variable {n p h : ℕ} {m : List ℕ} {P Q : Finset ℕ} {τ : QFinPlaces} {σ : QRealPlace}
    {ν : Bool} {l k : ℤ} {d : Frame (n+1)}
    [(model ν l k p (twist m)).IsElliptic]
  (z : Scope P Q l k h) (old : Place.Old Q l k) (hp : p ∈ P)
  (hm : m ∈ tuples (n+1) Q) (s : RowSize l k p (twist m)) (D : LinkedRow l k p m)
  (g : TangentRow τ σ ν l k p m d) (f : Atlas τ σ ν l k p m d)
include z old hp hm s D g f

theorem Atlas.isometry (x y : Space d.a d.b) :
    let e := Atlas.classes z.pool hm s g.layout f
    pairingAt (e x) (e y) = d.B.val x y := by
  intro e
  unfold pairingAt e
  rw [Atlas.names,Atlas.names]
  exact (TangentRow.evaluate z old hp hm s D g x y).symm

def Atlas.nullEquiv : radical d.B ≃ nullSet τ σ ν l k p (twist m) := by
  let e := Atlas.classes z.pool hm s g.layout f
  have r (x y : Space d.a d.b) : pairingAt (e x) (e y) = d.B.val x y :=
    Atlas.isometry z old hp hm s D g f _ _
  refine Equiv.subtypeEquiv e ?_
  intro x
  constructor
  · intro u y
    obtain ⟨v,rfl⟩ := e.surjective y
    exact (r x v).trans (u v)
  exact fun v y => (r x y).symm.trans (v (e y))

omit f in
theorem TangentRow.count :
    Nat.card (markedSet τ σ ν l k p (twist m)) = 2^(d.a+d.b) ∧
    Nat.card (nullSet τ σ ν l k p (twist m)) = Nat.card (radical d.B) := by
  obtain ⟨f⟩ := g.atlas
  refine ⟨?_,(Nat.card_congr (Atlas.nullEquiv z old hp hm s D g f)).symm⟩
  rw [← Nat.card_congr (Atlas.classes z.pool hm s g.layout f)]
  simp only [Space,F,Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_fin,pow_add]

#print axioms order_radical
#print axioms Atlas.isometry
#print axioms Atlas.nullEquiv
#print axioms TangentRow.count
end FourSelmer.Pick

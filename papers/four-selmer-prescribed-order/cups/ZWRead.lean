import ZWSymbol
import ZWTotal
import ZURes

/-! Pass from local tangent symbols to the value of the global
alternating form. Lift choices at the different finite places can be
made independently. The global four-lift is fixed. -/
noncomputable section
open WeierstrassCurve TauCeti ContCohomology CasselsRelations.Arith Classical
namespace FourSelmer.Bridge
open Delta FourSelmer.Replace

variable {X : WeierstrassCurve ℚ} [X.IsElliptic] {ρ : CasselsRelations.Arith.Places}
    {x y : Z1 (AbsoluteGaloisGroup ℚ) (X.TorsionCoeff 2)}
    {f : Lift x} {c : MS.LocalBr}
local notation "S" => X.selmerGroup (L:=Loc) ρ 2
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000

theorem cell_zero (a : Absolute.Cells ρ f y c)
    (h : localRep (ρ .real) y = 0) : c .real = 0 := by
  obtain ⟨b,_,e⟩ := a .real
  rw [←e,h,term,map_zero,map_zero]

theorem cell_sign {t : S} (e : H1pi _ _ y = t.val)
    (a : Absolute.Cells ρ f y c) (p : ℕ) [hp : Fact p.Prime]
    {v : ℂ} (w : v = 1 ∨ v = -1)
    (h : SymbolAt (p:=p) (X:=X⁄ℚ_[p]) (Quarta.loc (ρ (.finite p hp.out)) f)
      (localRep (ρ (.finite p hp.out)) y) v) :
    sgn (signAt c p) = v := by
  let i := CasselsRelations.Arith.Place.finite p hp.out
  obtain ⟨l,u,r⟩ := a i
  obtain ⟨k,d,h'⟩ := h
  have z : c i = term (localRep (ρ i) y) k (Quarta.loc (ρ i) f) := by
    rw [←r,←chain _ l k,choice_zero u d (FourLift.kummer ρ _ e i),zero_add]
  have j : c (.finite p hp.out) = 0 ↔ v = 1 := (congrArg (· = 0) z).to_iff.trans h'
  rw [signAt,dite_eq_left hp.out]
  rcases w with rfl|rfl
  · rw [ite_eq_left (j.mpr rfl),sgn_zero]
  rw [ite_eq_right (mt j.mp (by norm_num)),sgn_one]

theorem observe (u : Absolute.Complete X ρ) (s t : S)
    (d : H1pi _ _ x = s.val) (e : H1pi _ _ y = t.val)
    (f : Lift x) (h : localRep (ρ .real) y = 0)
    (ok : ∀ p : ℕ, [Fact p.Prime] → ℂ → Prop)
    (hfin : ∀ p : ℕ, ∀ [hp : Fact p.Prime], ∃ v : ℂ, ok p v ∧ (v = 1 ∨ v = -1) ∧
      SymbolAt (p:=p) (X:=X⁄ℚ_[p]) (Quarta.loc (ρ (.finite p hp.out)) f)
        (localRep (ρ (.finite p hp.out)) y) v) :
    FourSelmer.Place.Reading ok (sgn (Absolute.pairing u s t)) := by
  obtain ⟨c,i⟩ := Absolute.cell_exists ρ d f y
  have g := Absolute.read u (s:=s) (t:=t) (a:=total c) ⟨x,y,f,c,d,e,i,rfl⟩
  obtain ⟨a,b⟩ := total_sign c (cell_zero i h) (Absolute.support ρ e i) (Absolute.cell_two i) _ g
  refine ⟨_,a,fun p n => ?_,?_,b⟩
  · rw [signAt,dite_eq_right n,sgn_zero]
  intro p hp
  obtain ⟨v,o,tv,sv⟩ := hfin p
  rw [cell_sign e i p tv sv]
  exact o

#print axioms cell_sign
#print axioms observe
end FourSelmer.Bridge

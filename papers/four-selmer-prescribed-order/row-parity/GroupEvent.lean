import ElementaryType
import BlockOrder
open FourSelmer.GroupType FourSelmer.Flip
noncomputable section
namespace FourSelmer.Sample

structure Row where
  S₂ : Type
  S₄ : Type
  Sha : Type
  [add4 : AddCommGroup S₄]
  [addSha : AddCommGroup Sha]
  exponent : ∀ x : S₄, (4:ℕ) • x = 0
  rank : ℕ

attribute [instance] Row.add4 Row.addSha

def Row.r (x : Row) := Nat.log 2 (Nat.card x.S₂) - 2
def Row.j (x : Row) := doubleDim x.exponent
def Row.order (x : Row) := Nat.card x.S₄
def Row.event (x : Row) (m : ℕ) := x.rank = 0 ∧
  Nonempty (primary x.Sha ≃+ (Fin (2*m) → F))

def Row.valid (x : Row) : Prop :=
  ∃ r j : ℕ, j ≤ r ∧ Nat.card x.S₂ = 2^(r+2) ∧
    (j = 0 ↔ x.rank = 0 ∧ Nonempty (primary x.Sha ≃+ (Fin r → F))) ∧
    (x.rank = 0 → elementary x.Sha → j = 0) ∧
    Nonempty (x.S₄ ≃+ shape (r+2-j) j)

lemma Row.identify (x : Row) (h : x.valid) :
    x.j ≤ x.r ∧ x.order = 2^(x.r+2+x.j) ∧
    (x.j = 0 ↔ x.rank = 0 ∧ Nonempty (primary x.Sha ≃+ (Fin x.r → F))) := by
  obtain ⟨r,j,hjr,hr,hz,_,hg⟩ := h
  have he : x.r = r := by unfold Row.r; rw [hr,Nat.log_pow (by decide : 1 < 2)]; omega
  have hj : x.j = j := double_index x.exponent hg
  rw [he,hj]
  refine ⟨hjr,?_,hz⟩
  obtain ⟨e⟩ := hg
  unfold order; unfold shape at e
  rw [Nat.card_congr e.toEquiv,Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_zmod,
    Nat.card_zmod,Nat.card_fin,Nat.card_fin,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add]
  congr 1
  omega

lemma Row.order_iff (x : Row) (h : x.valid) (m : ℕ) :
    x.order = 4^(m+1) ↔ x.r + x.j = 2*m := by
  rw [(x.identify h).2.1,show (4:ℕ)=2^2 by decide,←pow_mul,
    pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)]
  omega

theorem Row.event_iff (x : Row) (h : x.valid) (m : ℕ) :
    x.event m ↔ x.r + 0 = 2*m ∧ x.j = 0 := by
  have hz := (x.identify h).2.2
  rw [←elementary_type] at hz
  unfold event
  rw [←elementary_type]
  constructor
  · rintro ⟨hr,he,hc⟩
    have hj : x.j = 0 := by
      obtain ⟨r,j,_,_,_,ha,hg⟩ := h
      exact (double_index x.exponent hg).trans (ha hr he)
    have hv := (hz.mp hj).2.2
    rw [hv,pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)] at hc
    exact ⟨hc,hj⟩
  · rintro ⟨hr,hj⟩
    rw [←hr,Nat.add_zero]
    exact hz.mp hj
#print axioms Row.order_iff
#print axioms Row.event_iff
end FourSelmer.Sample

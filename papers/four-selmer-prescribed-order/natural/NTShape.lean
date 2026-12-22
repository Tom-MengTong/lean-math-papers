import NTRanks
open FourSelmer.GroupType FourSelmer.Sample
noncomputable section
namespace FourSelmer.Pure

/-- The observed statistic uses the whole group, not its quotient. -/
def HasType (x : Row) (m : ℕ) (S : Set ℕ) :=
  ∃ k ≤ m, k ∈ S ∧ Nonempty (x.S₄ ≃+ shape (2+2*k) (m-k))

def Elementary (x : Row) := ∀ u : x.S₄, (2:ℕ) • u=0

structure Encodes (x : Row) (r j : ℕ) : Prop where
  small : j ≤ r
  card : Nat.card x.S₂ = 2^(r+2)
  type : Nonempty (x.S₄ ≃+ shape (r+2-j) j)

variable {x : Row} {r j m : ℕ} (e : Encodes x r j)

theorem valid_encodes (v : x.valid) : Encodes x x.r x.j := by
  obtain ⟨r,j,p,q,_,_,u⟩ := v
  have q₁ : x.r=r := by rw [Row.r,q,Nat.log_pow (by decide : 1<2)];omega
  have q₂ : x.j=j := double_index _ u
  rw [q₁,q₂]
  exact ⟨p,q,u⟩

lemma shape_card (u v : ℕ) : Nat.card (shape u v) = 2^(u+2*v) := by
  rw [Nat.card_prod,block_card 2 u,block_card 4 v,show (4:ℕ)=2^2 by decide,
    ←pow_mul,←pow_add]

include e

theorem Encodes.index : x.r=r ∧ x.j=j :=
  ⟨by rw [Row.r,e.card,Nat.log_pow (by decide : 1<2)];omega,
    double_index x.exponent e.type⟩

theorem Encodes.order : x.order = 4^(m+1) ↔ r+j=2*m := by
  have u := e.small
  rw [Row.order,Nat.card_congr e.type.some.toEquiv,shape_card,
    show (4:ℕ)=2^2 by decide,←pow_mul,pow_right_inj₀ (by decide : 0 < (2:ℕ))
      (by decide : (2:ℕ) ≠ 1)]
  omega

theorem Encodes.isType {k : ℕ} (o : x.order = 4^(m+1)) (s : k ≤ m) :
    Nonempty (x.S₄ ≃+ shape (2+2*k) (m-k)) ↔ r-m=k := by
  have v := e.order.mp o
  have w := e.small
  constructor
  · intro y
    have z : j=m-k := e.index.2.symm.trans (double_index x.exponent y)
    omega
  intro b
  rw [show 2+2*k=r+2-j by omega,show m-k=j by omega]
  exact e.type

theorem Encodes.probe (m : ℕ) (S : Set ℕ) :
    x.order = 4^(m+1) ∧ HasType x m S ↔ r+j=2*m ∧ r-m ∈ S := by
  constructor
  · rintro ⟨o,k,t,a,p⟩
    exact ⟨e.order.mp o,by rwa [(e.isType o t).mp p]⟩
  rintro ⟨t,u⟩
  have b : r-m ≤ m := by omega
  exact ⟨e.order.mpr t,_,b,u,(e.isType (e.order.mpr t) b).mpr rfl⟩

theorem Encodes.elementary : Elementary x ↔ j = 0 := by
  obtain ⟨a⟩ := e.type
  constructor
  · intro v
    have y : (Set.range (fun g : x.S₄ => (2:ℕ) • g)) = {0} := by
      ext z
      exact ⟨fun ⟨g,w⟩ => w.symm.trans (v g),fun b => ⟨0,(v 0).trans (Set.mem_singleton_iff.mp b).symm⟩⟩
    have q := twice_count a
    rw [y,Nat.card_coe_set_eq,Set.ncard_singleton] at q
    exact (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp
      ((q.symm).trans (pow_zero _).symm)
  rintro rfl z
  apply a.injective
  rw [map_nsmul,map_zero]
  apply Prod.ext
  · ext i
    exact (show ∀ t : ZMod 2, 2 • t = 0 by decide) _
  exact Subsingleton.elim _ _

#print axioms Encodes.probe
#print axioms Encodes.elementary
end FourSelmer.Pure

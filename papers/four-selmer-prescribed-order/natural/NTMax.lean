import GroupEvent

/-! Smith I §1.1: maximal number of copies of a given cyclic
group admitting a group injection into the torsion quotient. -/
open FourSelmer.GroupType
noncomputable section
namespace FourSelmer.Pure

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {r j n : ℕ}

abbrev Block (n r : ℕ) := Fin r → ZMod n

def Fits (n r : ℕ) (G : Type) [AddCommGroup G] :=
  ∃ f : Block n r →+ G, Function.Injective f

def Rank (n : ℕ) (G : Type) [AddCommGroup G] (r : ℕ) :=
  Fits n r G ∧ ∀ k, Fits n k G → k ≤ r

theorem Rank.unique {i j : ℕ} (e : Rank n G i) (f : Rank n G j) : i=j :=
  le_antisymm (f.2 _ e.1) (e.2 _ f.1)

theorem Rank.congr (e : G ≃+ H) (h : Rank n G r) : Rank n H r := by
  obtain ⟨⟨f,p⟩,v⟩ := h
  refine ⟨⟨e.toAddMonoidHom.comp f,e.injective.comp p⟩,?_⟩
  rintro k ⟨g,q⟩
  exact v k ⟨e.symm.toAddMonoidHom.comp g,e.symm.injective.comp q⟩

lemma block_card (n r : ℕ) : Nat.card (Block n r) = n^r := by
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_fin]

theorem two (h : ∀ x : G, (2:ℕ) • x = 0) (p : Nat.card G = 2^r) :
    Rank 2 G r := by
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [p];positivity)
  let := AddCommGroup.zmodModule h
  constructor
  · have u := degree p
    rw [←u]
    let e := (Module.finBasis (ZMod 2) G).equivFun.symm
    exact ⟨e.toAddEquiv.toAddMonoidHom,e.injective⟩
  rintro k ⟨f,hf⟩
  have v := Nat.card_le_card_of_injective f hf
  rwa [p,block_card,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at v

lemma double_mono [Finite H] {f : G →+ H} (h : Function.Injective f) :
    Nat.card (doubles G) ≤ Nat.card (doubles H) := by
  let t : doubles G → doubles H := fun x => ⟨f x.val,by
    obtain ⟨x,⟨z,rfl⟩⟩ := x
    exact ⟨f z,(map_nsmul f 2 z).symm⟩⟩
  exact Nat.card_le_card_of_injective t fun _ _ e => Subtype.ext (h (congrArg Subtype.val e))

def blockIso (k : ℕ) : Block 4 k ≃+ shape 0 k where
  toFun := fun x => (0,x)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv _x := Prod.ext (Subsingleton.elim _ _) rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

theorem four [Finite G] (h : ∀ x : G, (4:ℕ) • x = 0)
    (p : Nat.card (doubles G) = 2^j) : Rank 4 G j := by
  obtain ⟨u,v,⟨e⟩⟩ := GroupType.decompose G h
  have y : 2^v = (2:ℕ)^j := (twice_count e).symm.trans p
  have z := (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp y
  subst v
  constructor
  · let f := AddMonoidHom.inr (Block 2 u) (Block 4 j)
    exact ⟨e.symm.toAddMonoidHom.comp f,
      fun _ _ q => congrArg Prod.snd (e.symm.injective q)⟩
  rintro k ⟨f,hf⟩
  have c : Nat.card (doubles (Block 4 k)) = 2^k := twice_count (blockIso k)
  have d := double_mono hf
  rwa [p,c,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at d

#print axioms two
#print axioms four
end FourSelmer.Pure

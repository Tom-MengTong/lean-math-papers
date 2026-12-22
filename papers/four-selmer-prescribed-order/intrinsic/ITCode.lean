import GroupEvent

/-! A reversible numerical adapter for estimates parameterised by
Sample.Row. Its fields are bookkeeping only. No claim of Row.valid,
or of an arithmetic interpretation of its auxiliary groups, is made. -/
open FourSelmer.GroupType
namespace FourSelmer.Pick
noncomputable section

def indexCode (x : ℕ × ℕ) : Sample.Row where
  S₂ := Fin (2^(x.1 + 2))
  S₄ := shape 0 x.2
  Sha := ZMod 1
  rank := 0
  exponent := by
    intro v
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · change (4:ℕ) • v.2 = 0
      ext i
      rw [Pi.smul_apply,Pi.zero_apply,nsmul_eq_mul]
      rw [show ((4:ℕ) : ZMod 4) = 0 by decide,zero_mul]

@[simp] theorem indexCode_r (x : ℕ × ℕ) : (indexCode x).r = x.1 := by
  change Nat.log 2 (Nat.card (Fin (2^(x.1 + 2)))) - 2 = x.1
  rw [Nat.card_fin,Nat.log_pow (by decide : 1 < 2),Nat.add_sub_cancel]

@[simp] theorem indexCode_j (x : ℕ × ℕ) : (indexCode x).j = x.2 :=
  double_index (a:=0) (j:=x.2) (indexCode x).exponent ⟨AddEquiv.refl _⟩

#print axioms indexCode_r
#print axioms indexCode_j
end
end FourSelmer.Pick

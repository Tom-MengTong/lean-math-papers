import MarkedSha
import RadicalDegree

/-! A full set of additive representatives modulo a distinguished
subgroup of order four gives a marking. No rank hypothesis is used. -/
open FourSelmer.Flip FourSelmer.Chart
noncomputable section
namespace FourSelmer.Chart
variable {S H : Type} [AddCommGroup S] [AddCommGroup H] {a b : ℕ} {T : AddSubgroup S}

lemma smallEquiv (size : Nat.card T = 4) (exp : ∀ v : S, (2:ℕ) • v = 0) :
    Nonempty (Vec 2 ≃+ T) := by
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  have he (x : T) : (2:ℕ) • x = 0 := Subtype.ext (exp _)
  let _ := AddCommGroup.zmodModule (n:=2) he
  have eq := GroupType.degree (show Nat.card T = 2^2 from size)
  change Nonempty ((Fin 2 → F) ≃+ T)
  apply (congrArg (fun n => Nonempty ((Fin n → F) ≃+ T)) eq).mp
  exact ⟨(Module.finBasis F T).equivFun.toAddEquiv.symm⟩

theorem section_mark (toH : S →+ H)
    (kill : ∀ t ∈ T, toH t = 0) (size : Nat.card T = 4)
    (exp : ∀ v : S, (2:ℕ) • v = 0)
    (r : Space a b →+ S) (complete : ∀ s, ∃! x, s - r x ∈ T) :
    ∃ m : Mark S H toH a b, ∀ x : Space a b, m.rep (0,x) = r x := by
  obtain ⟨e⟩ := smallEquiv size exp
  let j : marked a b →+ S :=
    { toFun := fun v => (e v.1).val + r v.2
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Prod.fst_add,Prod.snd_add,map_add,AddSubgroup.coe_add]
        ac_rfl }
  have h (t : Vec 2) (x : Space a b) : j (t,x) - r x ∈ T := by
    change (e t).val + r x - r x ∈ T
    rw [add_sub_cancel_right]
    exact (e t).property
  have hj : Function.Bijective j := by
    constructor
    · rintro ⟨t,x⟩ ⟨u,y⟩ hx
      have hy := h u y
      rw [←hx] at hy
      obtain rfl : x = y := (complete _).unique (h _ _) hy
      have ht : (e t).val + r x = (e u).val + r x := hx
      rw [e.injective (Subtype.ext (add_right_cancel ht))]
    · intro s
      obtain ⟨x,hx,_⟩ := complete s
      obtain ⟨t,ht⟩ := e.surjective ⟨s-r x,hx⟩
      exact ⟨(t,x),by change (e t).val + r x = s; rw [ht]; exact sub_add_cancel _ _⟩
  let k := AddEquiv.ofBijective j hj
  have hk (t : Vec 2) : toH (k (t,0)) = 0 := by
    change toH ((e t).val + r 0) = 0
    rw [map_zero,add_zero]
    exact kill _ (e t).property
  refine ⟨⟨k,hk⟩,fun x => ?_⟩
  change (e 0).val + r x = r x
  simp

#print axioms smallEquiv
#print axioms section_mark
end FourSelmer.Chart

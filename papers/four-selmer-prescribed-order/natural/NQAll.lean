import NQBijection

/-! Passing between the two integer orderings needs only invariance
under multiplying the twisting parameter by a nonzero square. -/
open Finset
noncomputable section
open scoped Classical
namespace FourSelmer.Sieve

def stretch (u : ℕ) (x : Signed) : Signed := (x.1,u^2*x.2)
def Invariant {α : Type} (f : Signed → α) :=
  ∀ u, 0<u → ∀ x, 0<x.2 → f (stretch u x) = f x

lemma sf_mem {x : Signed} {H : ℕ} :
    x ∈ sfBox H ↔ (0 < x.2 ∧ x.2 ≤ H) ∧ Squarefree x.2 := by
  simp only [sfBox,free,mem_product,mem_univ,mem_filter,true_and,box_mem]

lemma signed_mem {x : Signed} {H : ℕ} :
    x ∈ signedBox H ↔ 0 < x.2 ∧ x.2 ≤ H := by
  simp only [signedBox,mem_product,mem_univ,true_and,box_mem]

lemma signed_card (H : ℕ) : (signedBox H).card = 2*H := by
  simp [signedBox]

lemma stretch_mem {H u : ℕ} {s : Signed} (p : 0<u) (h : s ∈ sfBox (H/u^2)) :
    stretch u s ∈ signedBox H := by
  have v := (sf_mem.mp h).1
  rw [signed_mem]
  exact ⟨mul_pos (pow_pos p _) v.1,by
    change u^2*s.2 ≤ H
    rw [mul_comm]
    exact Nat.mul_le_of_le_div _ _ _ v.2⟩

lemma decompose {s : Signed} {H : ℕ} (m : s ∈ signedBox H) :
    ∃ u ∈ box H.sqrt, ∃ t ∈ sfBox (H/u^2), stretch u t = s := by
  obtain ⟨p,b⟩ := signed_mem.mp m
  obtain ⟨u,n,z,q⟩ := exists_sq_mul_squarefree s.2
  have a := Nat.pos_of_ne_zero q.ne_zero
  have r : 0 < u := by
    rw [←z] at p
    by_contra! v
    simp [show u = 0 by omega] at p
  have y := z.le.trans b
  have t : u ≤ H.sqrt := Nat.le_sqrt.mpr (by
    rw [←sq];exact (Nat.le_mul_of_pos_right _ a).trans y)
  exact ⟨u,box_mem.mpr ⟨r,t⟩,(s.1,n),sf_mem.mpr
    ⟨⟨a,(Nat.le_div_iff_mul_le (pow_pos r 2)).mpr ((mul_comm _ _).le.trans y)⟩,q⟩,
    Prod.ext rfl z⟩

theorem sum_all (H : ℕ) (f : Signed → ℝ) :
    ∑ x ∈ signedBox H, f x =
      ∑ u ∈ box H.sqrt, ∑ t ∈ sfBox (H/u^2), f (stretch u t) := by
  rw [sum_sigma' (σ:=fun _ : ℕ => Signed)]
  symm
  apply sum_bij (fun x _ => stretch x.1 x.2)
  · intro x h
    exact stretch_mem (box_mem.mp (mem_sigma.mp h).1).1 (mem_sigma.mp h).2
  · rintro ⟨u,x⟩ a ⟨v,y⟩ b e
    obtain ⟨p,h⟩ := mem_sigma.mp a
    obtain ⟨q,z⟩ := mem_sigma.mp b
    have g : u^2*x.2=v^2*y.2 := congrArg Prod.snd e
    obtain ⟨rfl,t⟩ := unique (box_mem.mp p).1 (box_mem.mp q).1 (sf_mem.mp h).2 (sf_mem.mp z).2 g
    have g₁ := congrArg Prod.fst e
    have xy : x=y := Prod.ext g₁ t
    rw [xy]
  · intro s h
    obtain ⟨u,p,t,k,v⟩ := decompose h
    exact ⟨⟨u,t⟩,mem_sigma.mpr ⟨p,k⟩,v⟩
  intros;rfl

lemma size_all (H : ℕ) :
    ((signedBox H).card:ℝ) = ∑ u ∈ box H.sqrt, ((sfBox (H/u^2)).card:ℝ) := by
  simpa using sum_all H (fun _ => 1)

theorem test_all (H : ℕ) {α : Type} {f : Signed → α} (w : Invariant f) (U : Set α) :
    Walk.count (signedBox H) f U =
      ∑ u ∈ box H.sqrt, Walk.count (sfBox (H/u^2)) f U := by
  unfold Walk.count
  rw [sum_all]
  refine sum_congr rfl fun u h => sum_congr rfl fun x hx => ?_
  rw [w u (box_mem.mp h).1 x (sf_mem.mp hx).1.1]

#print axioms sum_all
#print axioms test_all
end FourSelmer.Sieve

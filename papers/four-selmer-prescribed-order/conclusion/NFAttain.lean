import NFSequence

/-! Both conditioning events are attained by genuine elliptic curves.
This step also rules out the dummy value for a singular equation by
the actual size of its assigned group. -/
open Finset Real Filter Topology FourSelmer.Gaussian FourSelmer.Fibers
open FourSelmer.Pick FourSelmer.Natural FourSelmer.Sample
open FourSelmer.Twist FourSelmer.Compare
noncomputable section
namespace FourSelmer.Smith

variable {W : WeierstrassCurve ℚ} [W.IsElliptic]
  {c κ R ε L X Y : ℝ} {r n : ℕ} {τ : QFinPlaces} {σ : QRealPlace}

theorem witness {J : Type} {S : Finset J} {x : J → Row}
    (p : 0 < orderMass n (mass S) (fun i => x i.val)) :
    ∃ i ∈ S, Nat.card (x i).S₄ = 4^(n+1) := by
  by_contra! h
  have z : orderMass n (mass S) (fun i => x i.val) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (h i i.property)
  exact (ne_of_gt p) z

theorem smooth {i : ℕ × ℕ} (p : Nat.card (pair τ σ i).S₄ = 4^(n+1)) :
    (Pick.model false 1 2 i.1 i.2).IsElliptic := by
  by_contra h
  simp only [pair,realRow,dite_eq_right h] at p
  change Nat.card (ZMod 1) = 4^(n+1) at p
  rw [Nat.card_eq_fintype_card,ZMod.card] at p
  exact (one_lt_pow₀ (by decide : (1:ℕ) < 4) (Nat.succ_ne_zero n)).ne p

def Realized (W : WeierstrassCurve ℚ) (τ : QFinPlaces) (σ : QRealPlace)
    (r : ℕ) (κ X Y : ℝ) (m : ℕ) : Prop :=
  (∃ i ∈ plane r κ X, (Pick.model false 1 2 i.1 i.2).IsElliptic ∧
    Nat.card (pair τ σ i).S₄ = 4^(m+1)) ∧
  ∀ sf : Bool, ∃ d : ℤ, (d ≠ 0 ∧ (d.natAbs:ℝ) ≤ Y) ∧
    (sf = true → Squarefree d) ∧ Nat.card (Tower.S (Twist.family W d) 4) = 4^(m+1)

lemma on_plane (p : Joint W c R ε 0 X L (height κ X) (plane r κ X)
        (pair τ σ) (fun i => width 1 2 i.1))
    (hm : centralOrder R (height κ X) n) (v : 0 ≤ Y)
    (o : ∀ sf, Bounds W c R ε Y (height κ X) n sf (plane r κ X) (pair τ σ)) :
    Realized W τ σ r κ X Y n := by
  obtain ⟨i,u,b⟩ := witness (p.sparse.orders _ hm).positive
  refine ⟨⟨i,u,smooth b,b⟩,fun sf => ?_⟩
  obtain ⟨d,g⟩ := (o sf).law.occurs
  obtain ⟨w,q⟩ := Finset.mem_filter.mp g
  exact ⟨d,((sample_floor v sf d).mp w).1,((sample_floor v sf d).mp w).2,q⟩

theorem attainable (e : Conclusion W c) (hc : r=3 ∨ r=5)
    (hk : 0 < κ) (hu : κ ≤ (10:ℝ)^(-6:ℤ)) :
    ∀ᶠ X : ℝ in atTop, ∀ (τ : QFinPlaces) (σ : QRealPlace),
      Realized W τ σ r κ X (high (height κ X)) (height κ X) := by
  obtain ⟨L,x⟩ := e.extend le_rfl zero_lt_one
  have g : Range W c 0 1 L := ⟨e,le_rfl,x⟩
  filter_upwards [g.plane hc hk hu] with X z τ σ
  exact on_plane (z τ σ) (self _) (exp_pos _).le ((z τ σ).explicitHeight _ (self _))

#print axioms attainable
end FourSelmer.Smith

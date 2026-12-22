import PXUnramified
import PXProjection
import PXPlace

/-! At odd primes away from the original root differences the correction
to the rank of the first projection is one Hilbert bit. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical TauCeti Module
open FourSelmer.Flip
namespace FourSelmer.Signed
open Patch
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1200000
variable {p : ℕ} [hp : Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "δ" => ‖(p:K)‖

lemma iso_units {N : Submodule F (ScalarH K)} (o : p ≠ 2)
    (u : ∀ x ∈ N, ∃ w : Kˣ, ‖(w:K)‖ = 1 ∧ x = value w) :
    ∀ x ∈ N, ∀ y ∈ N, pairBit x y = 0 := by
  intro x hx y hy
  obtain ⟨a,i,rfl⟩ := u _ hx
  obtain ⟨b,j,rfl⟩ := u _ hy
  exact units_zero o _ _ i j

variable {X : WeierstrassCurve ℚ_[p]} [X.IsElliptic] {e a b : ℚ_[p]}
    {r : Roots X e a b} {D : Flat X}

lemma undivided (o : p ≠ 2) (t : Aligned D r) (dim : finrank F (localImage D) = 2)
    (i : ‖a‖ = 1) (j : ‖b‖ = 1) (l : ‖b-a‖ = 1) :
    finrank F (image (U:=ScalarH K) (localImage D)) = 1 := by
  let v := fp ⟨p,hp.out⟩
  let _ : Finite (ScalarH K) := finite_sc v
  have g : finrank F (ScalarH K) = 2 := odd_dim ⟨p,hp.out⟩ o
  apply good_projection (loc_non v) g (g.trans dim.symm).le
  · apply iso_units o
    intro x h
    obtain ⟨P,rfl⟩ := t.fst.mp h
    exact r.unit i j P
  apply iso_units o
  intro x h
  obtain ⟨P,rfl⟩ := t.snd.mp h
  exact r.swap.unit (by rw [norm_neg,i]) l P

lemma divided_rank (o : p ≠ 2) (t : Aligned D r)
    (dim : finrank F (localImage D) = 2)
    (u v d : Kˣ) (i : ‖(u:K)‖ = 1) (j : ‖(v:K)‖ = 1)
    (m : ‖(d:K)‖ = δ) (a' : a = d.val*u.val) (b' : b = d.val*v.val) :
    finrank F (image (U:=ScalarH K) (localImage D)) =
    if pairBit (value (u*v)) (value d) = 0 then 1 else 2 := by
  let w := fp ⟨p,hp.out⟩
  let _ : Finite (ScalarH K) := finite_sc w
  have g : finrank F (ScalarH K) = 2 := odd_dim ⟨p,hp.out⟩ o
  let y := d*u
  have f : (y:K) = a := a'.symm
  have z : ‖(y:K)‖ = δ := by rw [f,a',norm_mul,i,m,mul_one]
  have l : ‖(u*v:Kˣ).val‖ = 1 := by rw [Units.val_mul,norm_mul,i,j,one_mul]
  have k : (value (u*v),value (-y)) ∈ localImage D := by
    apply t.mem.mpr
    refine ⟨.some e 0 r.point,Prod.ext ?_ ?_⟩
    · apply (value_eq_square _ _).mpr
      rw [r.first,a',b',Units.val_mul]
      exact ⟨d.val*u.val*v.val,by ring⟩
    apply congrArg value
    apply Units.ext
    rw [r.second_y,Units.val_neg,f]
  have q : value y ∈ image (U:=ScalarH K) (localImage D) := by
    apply t.fst.mpr
    refine ⟨.some (e+a) 0 r.swap.point,congrArg value (Units.ext ?_)⟩
    rw [r.second,f]
  have neq : value (u*v) ≠ value y := by
    intro eq
    exact no_square_norm (by rw [norm_mul,l,z,one_mul]) ((value_eq_square _ _).mp eq)
  have ny : value y ≠ 0 := mt (scalar_zero _).mp (no_square_norm z)
  have nz : value (-y) ≠ 0 :=
    mt (scalar_zero _).mp (no_square_norm (by rw [Units.val_neg,norm_neg,z]))
  have fxy : pairBit (value (u*v)) (value y) = pairBit (value (u*v)) (value d) := by
    rw [show y=d*u from rfl,v_mul d u,pair_comm,finite_add p,pair_comm (value d),
      units_zero o u (u*v) i l,add_zero]
  rw [← fxy]
  exact ram_projection (loc_non w) g dim k q neq ny nz (units_zero o _ _ l l)

#print axioms undivided
#print axioms divided_rank
end FourSelmer.Signed

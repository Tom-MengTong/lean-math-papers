module

public import CasselsArithmetic.TwoResidues

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

local notation "K" => ℚ_[2]

theorem obstruction_inv {z : ℤ} (e : (z:ZMod 4) = -1) (H C : ℤ)
    {t : K} (l : 1 < ‖t‖) :
    ¬IsSquare ((z:K)*(((z:K)*t^2+H)^2-20*C^2)) := by
  have tn := norm_pos_iff.mp (lt_trans zero_lt_one l)
  have gt : ‖t⁻¹‖ < 1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ l
  let r : ℤ_[2] := ⟨t⁻¹,gt.le⟩
  obtain ⟨w,hw⟩ := (PadicInt.norm_lt_one_iff_dvd (p := 2) r).mp gt
  intro a
  have b := a.div (show IsSquare ((t^2)^2) from ⟨_,sq _⟩)
  have i : IsSquare (↑((z:ℤ_[2])*(((z:ℤ_[2])+H*r^2)^2-20*C^2*(r^2)^2) : ℤ_[2]) : K) := by
    simp only [PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_pow,
      PadicInt.coe_intCast, show ((20:ℤ_[2]):K) = 20 by simpa using PadicInt.coe_natCast (p := 2) 20,
      show (r:K) = t⁻¹ from rfl]
    convert b using 1
    field_simp
  have red := red_square 2 i
  have rz : (PadicInt.toZModPow 2 r)^2 = 0 := by
    rw [hw,map_mul,map_natCast,mul_pow,show ((↑(2:ℕ):ZMod (2^2))^2) = 0 by decide,zero_mul]
  simp only [map_mul,map_pow,map_add,map_sub,rz,map_ofNat,map_intCast] at red
  change IsSquare ((z:ZMod 4)*((z+H*0)^2-20*C^2*0^2)) at red
  rw [e,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at red
  exact (by decide : ¬IsSquare ((-1:ZMod 4)*(-1)^2)) red

theorem quartic_excluded {z H C : ℤ} (e : (z:ZMod 4) = -1)
    (h : H ≡ 1 [ZMOD 8]) (c : C^2 ≡ 1 [ZMOD 8]) {x : K} (n : x ≠ 0)
    (w : IsSquare (x*z)) : ¬IsSquare (x*((x+H)^2-20*C^2)) := by
  intro sqr
  have zn : (z:K) ≠ 0 := by
    have a : z ≠ 0 := by intro r;rw [r,Int.cast_zero] at e;exact (by decide : (0:ZMod 4) ≠ -1) e
    exact_mod_cast a
  obtain ⟨y,ey⟩ := w
  let t := y/(z:K)
  have ht : x = z*t^2 := by unfold t;rw [div_pow,sq y,← ey];field_simp
  have nt : t ≠ 0 := fun eq => n (by rw [ht,eq];ring)
  rw [ht,mul_comm (z:K),mul_assoc] at sqr
  have u := (cancel_square _ nt).mp sqr
  rw [mul_comm (t^2)] at u
  rcases le_or_gt ‖t‖ 1 with l|l
  · exact obstruction32 e h c ⟨t,l⟩ u
  · exact obstruction_inv e H C l u

theorem source_two {r : Row} {D d : ℕ} (c : Certified r d) (e : D ≡ 13 [MOD 40])
    [(model (coeffA r D) (coeffB r D)).IsElliptic] {z : ℤ} (nz : (z:K) ≠ 0)
    (odd : (z:ZMod 4) = 1 ∨ (z:ZMod 4) = -1) :
    hit (coeffA r D) (coeffB r D) (z:K) ↔ atTwoSource z := by
  let k : K := (r.W : K)^2*D
  have kn : k ≠ 0 := by
    have : (r.W:K) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mp c.w_ne
    have dn : D ≠ 0 := by unfold Nat.ModEq at e;omega
    unfold k
    exact mul_ne_zero (pow_ne_zero _ this) (by exact_mod_cast dn)
  have b : (coeffB r D:K) = 5*k^2 := by unfold coeffB k;push_cast;ring
  constructor
  · intro t
    rcases odd with l|l
    · exact one_mod_four l
    rcases (hit_iff nz).mp t with u|u|⟨x,n,w,s⟩
    · exact Or.inl u
    · right
      push_cast
      apply (cancel_square _ kn).mp
      convert u using 1
      rw [b];ring
    obtain ⟨a,m⟩ := mod8_data c e
    exfalso
    apply quartic_excluded l a m n w
    have rel := congrArg (fun x : ℚ => (x:K)) (norm_relation r D)
    push_cast at rel
    simp only [Int.cast_mul,Int.cast_natCast]
    rw [show x*((x + halfA r * (D:K))^2 - 20*((r.N.natAbs:K)*D)^2) =
        x*(x^2+(coeffA r D:K)*x+(coeffB r D:K)) by
      unfold coeffA coeffT at rel
      unfold coeffA
      rw [twice_half] at rel ⊢
      push_cast at rel ⊢
      linear_combination (x/4)*rel]
    exact s
  · rintro (u|u)
    · exact hit_square nz u
    · apply (hit_five b).square_mul_iff nz
      simpa using u

end
end CasselsRelations.Arith

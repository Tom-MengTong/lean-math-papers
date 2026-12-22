import QRegular
/-! A square factor shared with the imposed modulus. Translation by
l/p² gives a character of order p since R is squarefree. -/
open Finset FourSelmer.NormGrid
namespace FourSelmer.Arc.Expand
noncomputable section
variable {l R p : ℕ} [NeZero l]
lemma torsion_shift (hp : p.Prime) (hs : Squarefree R) (hd : p ∣ R) (he : p^2 ∣ l) :
    ∃ w : ZMod l, (R:ZMod l)*w ≠ 0 ∧ (p:ZMod l)*((R:ZMod l)*w) = 0 := by
  obtain ⟨k,hk⟩ := he
  have hl : 0 < l := NeZero.pos l
  have hkp : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hl : 0 < p^2*k)
  refine ⟨k,?_,?_⟩
  · intro hz
    have h₀ : l ∣ R*k := (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_mul,hz])
    rw [hk] at h₀
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
      (by rw [←sq]; exact Nat.dvd_of_mul_dvd_mul_right hkp h₀)
  · rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,hk,sq,←mul_assoc]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ hd) (dvd_refl k)

omit [NeZero l] in
lemma torsion_ann {x : ZMod l} (hp : p.Prime) (hx : x ≠ 0) (hk : (p:ZMod l)*x = 0)
    (z : ℤ) (hz : (z:ZMod l)*x = 0) : (z:ZMod p) = 0 := by
  by_contra hn
  have ht : ¬ p ∣ z.natAbs := by
    intro hd
    exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hd))
  have he : IsCoprime (p:ℤ) z := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa only [Int.natAbs_natCast] using hp.coprime_iff_not_dvd.mpr ht)
  obtain ⟨u,v,he⟩ := he
  have hc := congrArg (fun a : ℤ => (a:ZMod l)) he
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] at hc
  apply hx
  calc
    x = ((u:ZMod l)*(p:ZMod l)+(v:ZMod l)*(z:ZMod l))*x := by rw [hc,one_mul]
    _ = 0 := by rw [add_mul,mul_assoc,hk,mul_assoc,hz,mul_zero,mul_zero,add_zero]

lemma wild (hp : p.Prime) (hs : Squarefree R) (hd : p ∣ R) (he : p^2 ∣ l)
    (h : ℤ) (a : (ZMod l)ˣ) (x : ℤ) (hn : progress R h a x ≠ 0) :
    ((2*h*x:ℤ):ZMod p) = 0 := by
  obtain ⟨w,h₀,h₁⟩ := torsion_shift hp hs hd he
  let u := (R:ZMod l)*w
  have h₂ : (R:ZMod l) * u = 0 := by
    obtain ⟨k,hk⟩ := hd
    conv_lhs => lhs; rw [hk,Nat.cast_mul,mul_comm]
    rw [mul_assoc,show (p:ZMod l)*u = 0 from h₁,mul_zero]
  have hu : u^2 = 0 := by
    rw [sq]
    change u * ((R:ZMod l)*w) = 0
    rw [←mul_assoc,mul_comm u,h₂,zero_mul]
  let y := (a:ZMod l)*(((2*h*x:ℤ):ZMod l)*u)
  have ha : ZMod.stdAddChar y * progress R h a x = progress R h a x := by
    unfold progress
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight w)
    intro z
    rw [coord,coord,←AddChar.map_add_eq_mul]
    congr 1
    change y + _ = _ * ((x:ZMod l)+(R:ZMod l)*(z+w))^2
    unfold y
    rw [mul_add (R:ZMod l) z w,←add_assoc,add_sq _ ((R:ZMod l)*w),show ((R:ZMod l)*w)^2 = 0 from hu]
    push_cast
    change (a:ZMod l)*(2*(h:ZMod l)*(x:ZMod l)*u) + _ = _ * (_ + 2*((x:ZMod l)+(R:ZMod l)*z)*u+0)
    linear_combination -2*(a:ZMod l)*(h:ZMod l)*z * h₂
  have ht := char_inj y (mul_right_cancel₀ hn (ha.trans (one_mul _).symm))
  exact torsion_ann hp h₀ h₁ _ (a.isUnit.mul_right_eq_zero.mp ht)

#print axioms wild
end
end FourSelmer.Arc.Expand

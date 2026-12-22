import CylinderCount

/-! Pigeonhole on two mesh remainders and one linear address.
In the difference the mesh cancels exactly, including in the
strict bound on the quadratic form. -/
namespace FourSelmer.Short
open Finset
variable {A U : ℕ}

abbrev Point := ℤ × ℤ × ℤ
def address (N : ℕ) (C D : ℤ) (x : Point) : Point :=
  ((x.1-C*(x.2.1/mesh)-D*(x.2.2/mesh))%N,x.2.1%mesh,x.2.2%mesh)

lemma mod_mem {m : ℕ} (hm : 0 < m) (x : ℤ) : x%(m:ℤ) ∈ Ico 0 (m:ℤ) := by
  have h : 0 < (m:ℤ) := by exact_mod_cast hm
  exact mem_Ico.mpr ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩

theorem pair (ha : 0 < A) (hu : 0 < U) (C D : ℤ) :
    ∃ v w : Point, v ≠ w ∧ address (2*A*U) C D v = address (2*A*U) C D w ∧
      (v.1-w.1)^2 < ((2*A*U:ℕ):ℤ) ∧
      2*((A:ℤ)*v.2.1^2+(U:ℤ)*v.2.2^2) < (mesh:ℤ)^2*A*U ∧
      2*((A:ℤ)*w.2.1^2+(U:ℤ)*w.2.2^2) < (mesh:ℤ)^2*A*U := by
  obtain ⟨s,hs,h⟩ := section_points ha hu
  let N := 2*A*U
  have hn : 0 < N := by unfold N; positivity
  let T := Ico 0 (N:ℤ) ×ˢ Ico 0 (mesh:ℤ) ×ˢ Ico 0 (mesh:ℤ)
  let I := Ico 0 (width N:ℤ)
  have hc : T.card < (I ×ˢ s).card := by
    simp only [T,I,card_product,Int.card_Ico,sub_zero,Int.toNat_natCast]
    rw [←mul_assoc]
    exact hs
  have maps (x : Point) : address N C D x ∈ T := by
    rw [mem_product,mem_product]
    have hm : 0 < mesh := by unfold mesh; norm_num
    exact ⟨mod_mem hn (x.1-C*(x.2.1/mesh)-D*(x.2.2/mesh)),
      mod_mem hm x.2.1,mod_mem hm x.2.2⟩
  obtain ⟨v,hv,w,hw,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f:=address N C D) (fun x _ => maps x)
  exact ⟨v,w,hne,he,width_small hn _ _ (mem_product.mp hv).1 (mem_product.mp hw).1,
    h _ (mem_product.mp hv).2,h _ (mem_product.mp hw).2⟩

lemma sub_eq {x y : ℤ} (h : x%(mesh:ℤ) = y%(mesh:ℤ)) :
    x-y = (mesh:ℤ)*(x/mesh-y/mesh) := by
  rw [mul_sub]
  linarith [Int.emod_add_mul_ediv x mesh,Int.emod_add_mul_ediv y mesh]

lemma shrink {y z y' z' u v : ℤ}
    (h1 : 2*((A:ℤ)*y^2+(U:ℤ)*z^2) < (mesh:ℤ)^2*A*U)
    (h2 : 2*((A:ℤ)*y'^2+(U:ℤ)*z'^2) < (mesh:ℤ)^2*A*U)
    (h3 : y-y' = (mesh:ℤ)*u) (h4 : z-z' = (mesh:ℤ)*v) :
    (A:ℤ)*u^2+(U:ℤ)*v^2 < 2*A*U := by
  have ht : (A:ℤ)*(y-y')^2+(U:ℤ)*(z-z')^2 < 2*(mesh:ℤ)^2*A*U := by
    linarith [mul_nonneg (Int.natCast_nonneg A) (sq_nonneg (y+y')),
      mul_nonneg (Int.natCast_nonneg U) (sq_nonneg (z+z'))]
  rw [h3,h4] at ht
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (mesh:ℤ))
  linarith

/-- The argument is uniform in the two coefficients of the lattice. -/
theorem vector (ha : 0 < A) (hu : 0 < U) (C D : ℤ) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (2*(A:ℤ)*U) ∣ x-C*y-D*z ∧ x^2 < 2*(A:ℤ)*U ∧ (A:ℤ)*y^2+U*z^2 < 2*(A:ℤ)*U := by
  obtain ⟨v,w,hne,he,hx,h1,h2⟩ := pair ha hu C D
  simp only [address,Prod.mk.injEq] at he
  obtain ⟨h,hy,hz⟩ := he
  have h3 := sub_eq hy
  have h4 := sub_eq hz
  refine ⟨v.1-w.1,v.2.1/mesh-w.2.1/mesh,v.2.2/mesh-w.2.2/mesh,?_,?_,
    by push_cast at hx; exact hx,shrink h1 h2 h3 h4⟩
  · by_contra! a
    rw [a.2.1,mul_zero] at h3
    rw [a.2.2,mul_zero] at h4
    exact hne (Prod.ext (sub_eq_zero.mp a.1) (Prod.ext (sub_eq_zero.mp h3) (sub_eq_zero.mp h4)))
  · have hb := Int.ModEq.dvd (n:=((2*A*U:ℕ):ℤ))
      (a:=w.1-C*(w.2.1/mesh)-D*(w.2.2/mesh))
      (b:=v.1-C*(v.2.1/mesh)-D*(v.2.2/mesh)) h.symm
    push_cast at hb
    convert hb using 1
    ring

#print axioms vector
end FourSelmer.Short

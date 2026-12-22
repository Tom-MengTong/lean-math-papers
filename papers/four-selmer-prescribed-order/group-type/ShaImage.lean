import KummerRows

namespace FourSelmer.GroupType.Rows
variable {R A G H : Type*} [AddCommGroup R] [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] (D : Rows R A G H)

theorem pi_count :
    Nat.card D.p.range = Nat.card D.k.range *
      Nat.card (Set.range fun x : G => (2 : ℕ) • D.b x) := by
  let f := D.a.comp D.p.range.subtype
  have hk : D.a.ker = D.k.range := by
    ext x
    exact D.ex2 x
  have hle : D.a.ker ≤ D.p.range := by
    rw [hk]
    rintro _ ⟨x,rfl⟩
    exact ⟨D.l x,D.proj x⟩
  let e : f.ker ≃ D.a.ker :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,hle x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ht (g : G) : D.a (D.p g) = 2 • D.b g := by
    rw [← D.inc,D.comp,map_nsmul]
  have he : (f.range : Set H) = Set.range (fun x : G => (2:ℕ) • D.b x) := by
    ext x
    constructor
    · rintro ⟨⟨a,g,rfl⟩,rfl⟩
      exact ⟨g,(ht g).symm⟩
    · rintro ⟨g,rfl⟩
      exact ⟨⟨D.p g,g,rfl⟩,ht g⟩
  rw [← he,← hk,← Nat.card_congr e]
  exact (AddSubgroup.card_ker_mul_card_range f).symm

theorem rank_components {j rank s : ℕ}
    (hj : Nat.card D.p.range = 4 * 2^j)
    (hr : Nat.card D.k.range = 4 * 2^rank)
    (hs : Nat.card (Set.range fun x : G => (2 : ℕ) • D.b x) = 2^s) :
    j = rank + s := by
  rw [D.pi_count,hr,hs,mul_assoc,← pow_add] at hj
  exact (pow_right_inj₀ (by decide : 0 < (2:ℕ)) (by decide : (2:ℕ) ≠ 1)).mp
    (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hj.symm)

theorem structure_from_rows [Finite G] {r j : ℕ}
    (ha : ∀ a : A, 2 • a = 0)
    (hk : Nat.card (D.k '' {t : R | 2 • t = 0}) = 4)
    (hr : Nat.card A = 2^(r+2)) (hj : Nat.card D.p.range = 4 * 2^j) :
    Nonempty (G ≃+ shape (r+2-j) j) := by
  have eq : (D.i.ker : Set A) = D.k '' {t : R | 2 • t = 0} := by
    ext x
    exact D.torsion x
  rw [← eq] at hk
  exact exact_shape D.i D.p D.middle D.comp D.lifts ha hk hr hj

#print axioms structure_from_rows
#print axioms rank_components
end FourSelmer.GroupType.Rows

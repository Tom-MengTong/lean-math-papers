module

public import VisibilityTwins.Primes

@[expose] public section

/-! The finite passage from signed prime pairs to distinct parameters. -/
namespace VisibilityTwins.Input

lemma u_classes {U : ℤ} (h : ∃ x : ℤ, U = 19 + 400920*x) :
    U.natAbs % 24 = 19 ∨ U.natAbs % 24 = 5 := by
  obtain ⟨x,hx⟩ := h
  omega

lemma v_classes {V : ℤ} (h : ∃ y : ℤ, V = 11 + 400920*y) :
    V.natAbs % 24 = 11 ∨ V.natAbs % 24 = 13 := by
  obtain ⟨y,hy⟩ := h
  omega

theorem norm_lower (U V : ℤ) (hV : V ≠ 0) :
    40*(U*V) < normForm U V := by
  have he : normForm U V = 40*U*V+(U-398600*V)^2+230480*V^2 := by
    unfold normForm
    ring
  nlinarith [sq_nonneg (U-398600*V),sq_pos_of_ne_zero hV]

/-- Prime values in the prescribed progressions with equal signs
automatically give valid inputs. -/
def ofPrimePair (U V : ℤ) (q : ℕ) (hu : ∃ x : ℤ, U = 19 + 400920*x)
    (hv : ∃ y : ℤ, V = 11 + 400920*y) (hs : 0 < U*V)
    (he : (q : ℤ) = normForm U V) (pu : U.natAbs.Prime)
    (pv : V.natAbs.Prime) (pq : q.Prime) : Input := by
  have hb := norm_lower U V (Int.natAbs_pos.mp pv.pos)
  rw [← he,← Int.natAbs_of_nonneg hs.le,Int.natAbs_mul] at hb
  have h : 40 * (U.natAbs*V.natAbs) < q := by exact_mod_cast hb
  have hu' : U.natAbs ≤ U.natAbs*V.natAbs := Nat.le_mul_of_pos_right _ pv.pos
  have hv' : V.natAbs ≤ U.natAbs*V.natAbs := Nat.le_mul_of_pos_left _ pu.pos
  have := u_classes hu
  have := v_classes hv
  exact ⟨U,V,q,hu,hv,hs,he,pu,pv,pq,by omega,by omega,by omega⟩

theorem parameter_bound (i : Input) : 40 * i.D < (i.q : ℤ)^2 := by
  rw [D,← mul_assoc, sq]
  exact mul_lt_mul_of_pos_right
    ((norm_lower i.U i.V (Int.natAbs_pos.mp i.primeV.pos)).trans_eq i.eqn.symm)
    (by exact_mod_cast i.primeQ.pos)

lemma tag {p : ℕ} (hp : p.Prime) (i : Input) (h : p ∣ i.D.natAbs) :
    p = i.U.natAbs ∨ p = i.V.natAbs ∨ p = i.q := by
  rw [D,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hp.dvd_mul,hp.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hp i.primeU, Nat.prime_dvd_prime_iff_eq hp i.primeV,
    Nat.prime_dvd_prime_iff_eq hp i.primeQ] at h
  tauto

theorem D_injective : Function.Injective D := by
  intro i j hd
  have hu := u_classes i.Uprog
  have hv := v_classes i.Vprog
  have hu' := u_classes j.Uprog
  have hv' := v_classes j.Vprog
  have hq := j.q_residues.1
  have h1 := tag i.primeU j (by
    rw [← hd,D,Int.natAbs_mul,Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have h2 := tag i.primeV j (by
    rw [← hd,D,Int.natAbs_mul,Int.natAbs_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have ha := Int.natAbs_eq_natAbs_iff.mp (show i.U.natAbs = j.U.natAbs by omega)
  have hb := Int.natAbs_eq_natAbs_iff.mp (show i.V.natAbs = j.V.natAbs by omega)
  obtain ⟨x,hx⟩ := i.Uprog
  obtain ⟨y,hy⟩ := i.Vprog
  obtain ⟨z,hz⟩ := j.Uprog
  obtain ⟨w,hw⟩ := j.Vprog
  have e1 : i.U = j.U := by omega
  have e2 : i.V = j.V := by omega
  have e3 : i.q = j.q := by
    have hh := i.eqn
    rw [e1,e2,← j.eqn] at hh
    exact_mod_cast hh
  cases i
  cases j
  simp only at e1 e2 e3
  subst_vars
  rfl

/-- The passage to a parameter count incurs no loss of multiplicity. -/
theorem count (s : Finset Input) (X : ℕ) (hx : ∀ i ∈ s, i.q ≤ X) :
    (s.image D).card = s.card ∧ ∀ d ∈ s.image D, 0 < d ∧ 40*d < (X:ℤ)^2 := by
  refine ⟨Finset.card_image_of_injective _ D_injective,?_⟩
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
  have hb : (i.q:ℤ) ≤ X := by exact_mod_cast hx i hi
  exact ⟨i.D_pos,i.parameter_bound.trans_le (by gcongr)⟩

end VisibilityTwins.Input

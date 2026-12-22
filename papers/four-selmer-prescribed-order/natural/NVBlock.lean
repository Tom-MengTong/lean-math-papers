import NTMax

/-! The pure rank is the actual maximum. An injection one level
up descends without choosing an additive section of reduction. -/
noncomputable section
namespace FourSelmer.Pure

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {r n : ℕ}

def width (n : ℕ) (G : Type) [AddCommGroup G] := sSup {r | Fits n r G}

theorem max_rank [Finite G] (p : 1 < n) : Rank n G (width n G) := by
  have u : {r | Fits n r G}.Nonempty :=
    ⟨0,0,fun _ _ _ => Subsingleton.elim _ _⟩
  have b : BddAbove {r | Fits n r G} := by
    refine ⟨Nat.card G,?_⟩
    rintro r ⟨f,h⟩
    have t := Nat.card_le_card_of_injective _ h
    rw [block_card] at t
    exact (Nat.lt_pow_self p).le.trans t
  exact ⟨Nat.sSup_mem u b,fun k e => le_csSup b (show k ∈ {r | Fits n r G} from e)⟩

def reduce (n r : ℕ) : Block (n*2) r →+ Block n r where
  toFun x i := ZMod.castHom (dvd_mul_right n 2) (ZMod n) (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma reduce_onto (n r : ℕ) : Function.Surjective (reduce n r) := by
  intro x
  choose y v using fun i => ZMod.castHom_surjective (dvd_mul_right n 2) (x i)
  exact ⟨y,funext v⟩

variable [NeZero n]

lemma reduce_coord (x : Block (n*2) r) (i : Fin r) :
    reduce n r x i = ((x i).val : ZMod n) := by
  conv => lhs;change ZMod.castHom (dvd_mul_right n 2) (ZMod n) (x i)
  exact (congrArg (ZMod.castHom (dvd_mul_right n 2) (ZMod n))
    (ZMod.natCast_zmod_val (x i)).symm).trans (map_natCast _ _)

lemma reduce_zero {x : Block (n*2) r} (t : reduce n r x = 0) :
    ∃ z : Block (n*2) r, n • z=x := by
  have h (i : Fin r) : ∃ a : ℕ, (x i).val = n*a :=
    (ZMod.natCast_eq_zero_iff _ _).mp ((reduce_coord x i).symm.trans (congrFun t i))
  choose a u using h
  refine ⟨fun i => (a i : ZMod (n*2)),?_⟩
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,←Nat.cast_mul,←u,ZMod.natCast_zmod_val]

lemma killed {x : Block (n*2) r} (t : (2:ℕ) • x=0) : reduce n r x=0 := by
  funext i
  rw [reduce_coord]
  have e : ((2*(x i).val:ℕ) : ZMod (n*2)) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,←nsmul_eq_mul]
    exact congrFun t i
  have d := (ZMod.natCast_eq_zero_iff _ _).mp e
  conv at d => lhs;rw [mul_comm n 2]
  rw [Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at d
  exact (ZMod.natCast_eq_zero_iff _ _).mpr d

theorem step (p : G →+ H) (a : ∀ x : H, n • x=0)
    (e : ∀ x, p x=0 → (2:ℕ) • x=0) (u : Fits (n*2) r G) :
    Fits n r H := by
  obtain ⟨f,h⟩ := u
  have v : (reduce n r).ker ≤ (p.comp f).ker := by
    intro x k
    obtain ⟨z,rfl⟩ := reduce_zero (AddMonoidHom.mem_ker.mp k)
    rw [AddMonoidHom.mem_ker,map_nsmul,a]
  let g := (reduce n r).liftOfSurjective (reduce_onto n r) ⟨p.comp f,v⟩
  refine ⟨g,(injective_iff_map_eq_zero g).2 ?_⟩
  intro y b
  obtain ⟨x,rfl⟩ := reduce_onto n r y
  have s : p (f x)=0 := by
    unfold g AddMonoidHom.liftOfSurjective at b
    rw [AddMonoidHom.liftOfRightInverse_comp_apply] at b
    exact b
  apply killed
  exact h (by rw [map_nsmul,e _ s,map_zero])

#print axioms max_rank
#print axioms step
end FourSelmer.Pure

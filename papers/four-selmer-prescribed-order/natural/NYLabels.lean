import NYRam

/-! Localization and the finite partition by signed congruence data. -/
open FourSelmer.Sieve Finset
noncomputable section
namespace FourSelmer.Character

def indexed (d : ℤ) : X ℚ := equiv ⟨Twist.part d,Twist.part_free d⟩

lemma indexed_eq {d : ℤ} (h : Squarefree d) : indexed d = equiv ⟨d,h⟩ :=
  congrArg equiv (Subtype.ext (Twist.part_id h))

abbrev Tuple (B : ℕ) := X ℝ × (∀ (p : ℕ) [Fact p.Prime], p ∣ B → X ℚ_[p])

def tuple (B : ℕ) (χ : X ℚ) : Tuple B := (loc ℝ χ, fun p _ _ => loc ℚ_[p] χ)

def label (B : ℕ) (χ : X ℚ) := code B (encode (equiv.symm χ).val)

variable {B Y : ℕ} {i : Index}

theorem tuple_eq (L : Level B) (χ ψ : X ℚ) :
    tuple B χ = tuple B ψ ↔ label B χ = label B ψ := by
  obtain ⟨x,rfl⟩ := equiv.surjective χ
  obtain ⟨y,rfl⟩ := equiv.surjective ψ
  rw [label,label,Equiv.symm_apply_apply,Equiv.symm_apply_apply,
    ←tuple_integer L x.property y.property]
  have t (K : Type) [Field K] [CharZero K] :
      loc K (equiv x) = loc K (equiv y) ↔ IsSquare ((x.val:K)*y.val) := by
    change loc K (ofInt ℚ x.property.ne_zero) = loc K (ofInt ℚ y.property.ne_zero) ↔ _
    rw [loc_int,loc_int,same]
  rw [tuple,tuple,Prod.mk.injEq,Agree,t]
  refine and_congr_right fun _ => ⟨fun a p hp e => (t ℚ_[p]).mp ?_,fun h => ?_⟩
  · exact congrFun (@congrFun _ _ _ _ (congrFun a p) hp) e
  · funext p hp e
    exact (t ℚ_[p]).mpr (h p e)

theorem free_row (L : Level B) (h : i ∈ cells B) {n : ℕ} (w : n ∈ cluster B i Y) :
    Squarefree (value (row i n)) := by
  rw [←Int.squarefree_natAbs,value_abs]
  obtain ⟨_,s,u,_⟩ := cluster_mem.mp w
  have t := (index_mem.mp h).1.1
  exact Nat.squarefree_mul_iff.mpr ⟨(u.of_dvd_right t).symm,L.sf.squarefree_of_dvd t,s⟩

lemma encoding {s : Signed} (h : Squarefree (value s)) : encode (value s) = s := by
  have v : s ∈ pairs true s.2 := by
    have k := Int.squarefree_natAbs.mpr h
    rw [value_abs] at k
    exact pairs_mem.mpr ⟨⟨Nat.pos_of_ne_zero k.ne_zero,le_rfl⟩,fun _ => k⟩
  exact (value_inj v (decode _).symm).symm

def line (i : Index) (n : ℕ) := indexed (value (row i n))

theorem line_eq (L : Level B) (h : i ∈ cells B) {n : ℕ} (w : n ∈ cluster B i Y) :
    label B (line i n) = i ∧ height B (line i n) = n := by
  have r := free_row L h w
  obtain ⟨u,v⟩ := recover h w
  rw [line,indexed_eq r,label,Equiv.symm_apply_apply,height_rep,encoding r,u,value_abs]
  have j : (row i n).2.gcd B = a i := congrArg a u
  rw [j,v]
  exact ⟨rfl,rfl⟩

theorem hits (L : Level B) (h : i ∈ cells B) :
    ∃ χ : X ℚ, label B χ=i := by
  obtain ⟨k,w,t⟩ := mem_image.mp (index_mem.mp h).2
  obtain ⟨u,n,e,s⟩ := exists_sq_mul_squarefree k
  have g := (mem_filter.mp w).2
  rw [←e,Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0<2)] at g
  have z : key B n = units i := by rw [←key_square L g.1 n,e,t]
  exact ⟨line i n,(line_eq L h (Y:=n) (cluster_mem.mpr
    ⟨⟨Nat.pos_of_ne_zero s.ne_zero,le_rfl⟩,s,g.2,z⟩)).1⟩

#print axioms tuple_eq
#print axioms line_eq
#print axioms hits
end FourSelmer.Character

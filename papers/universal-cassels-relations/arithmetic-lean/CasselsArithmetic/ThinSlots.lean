module

public import CasselsArithmetic.OuterCover

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section
open TauCeti ContCohomology QuotientAddGroup
open Isogeny.Hom (ofIsogeny)
variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {o : Old I} {J : Type} {f : J → ℕ}
  [(model (coeffA r D) (coeffB r D)).IsElliptic] [(Xcurve r D).IsElliptic]
  (ψ : Isogeny (Xcurve r D).toAffine (model (coeffA r D) (coeffB r D)).toAffine)
  (τ : Places) (d : ψ.degree = 2)
  (h : Good r D) (c : Certified r o.d) (s : ReadCover o D f) (v : covered o r)

def ThinSlot (M : Type) [AddCommGroup M] : Prop := ∃ b : M, ∀ a, a = 0 ∨ a = b

theorem nonsquare_integer {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∃ z : ℤ, ‖(z:ℚ_[p])‖ = 1 ∧ ¬IsSquare (z:ℚ_[p]) := by
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have e : PadicInt.toZMod (a.val:ℤ_[p]) = a := by rw [map_natCast,ZMod.natCast_zmod_val]
  have i : ‖(a.val:ℤ_[p])‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt (by
      rw [small_iff,e];exact nonsq_ne ha))
  refine ⟨a.val,?_,?_⟩
  · rw [Int.cast_natCast,← PadicInt.coe_natCast,← PadicInt.norm_def,i]
  rw [Int.cast_natCast,← PadicInt.coe_natCast,unit_square hp (by rw [e];exact nonsq_ne ha),e]
  exact ha

include τ d h in
theorem thin_at {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {t : ℚ_[p]} (ht : ‖t‖ = ‖(p:ℚ_[p])‖)
    (mt : hit (coeffA r D) (coeffB r D) t) :
    ThinSlot (LocalError ψ (finitePlace p)) := by
  obtain ⟨η,j⟩ := identify_two (G := AbsoluteGaloisGroup ℚ)
    (ψ.natCard_kerCoeff_eq_degree.trans d) (natCard_kummerCoeff (two_unit ℚ))
  obtain ⟨z,hz,nz⟩ := nonsquare_integer hp
  have ne : z ≠ 0 := by intro a;rw [a,Int.cast_zero,norm_zero] at hz;exact zero_ne_one hz
  obtain ⟨b,eb⟩ := intRow_exists ψ j ne
  refine ⟨diagonal ψ τ b (finitePlace p),fun y => ?_⟩
  obtain ⟨x,nx,a⟩ := slot_read ψ d h.only_two.1 j τ p y
  rcases odd_line_step hp nx hz nz ht mt with k|k
  · obtain ⟨u,eu⟩ := intRow_exists ψ j (by decide : (1:ℤ) ≠ 0)
    have r := (a 1 u eu).mp (by simpa using k)
    exact .inl (r.trans ((intRow_zero ψ d h.only_two.1 j τ eu p).mpr
      (hit_square (by simp) (by simp))))
  exact .inr ((a z b eb).mp k)

include τ d h s v in
theorem retained_thin (p : Nat.Primes) (k : retained f p.val) :
    ThinSlot (LocalError ψ (fp p)) := by
  rcases p with ⟨p,hp⟩
  change retained f p at k
  rcases k with rfl | ⟨i,rfl⟩
  · apply thin_at ψ τ d h (p:=5) (by decide) (t:=5) (by norm_num)
    exact hit_five (k := (r.W:ℚ_[5])^2*D) (by unfold coeffB;push_cast;ring)
  let _ : Fact (f i).Prime := ⟨hp⟩
  obtain ⟨g,t⟩ := s.roots
  obtain ⟨u,m,_⟩ := t.lift_root i
  have e : (u : ℚ_[f i])^2 = 5 := by
    rw [← PadicInt.coe_pow,m]
    simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := f i) 5
  obtain ⟨ha,_,hb,_⟩ := norm_coefficients (t.large i) t.sf (t.dv i) (s.away v i)
  have odd : 2 < f i := by have := t.large i;omega
  have root := source_root r D _ e
  have nm := (image_line odd root ha hb (square_coefficients r D e).1).1
  obtain ⟨w,eq,gp⟩ := project_root root (h.roots_ne e).1
  exact thin_at ψ τ d h odd nm ⟨w,eq,_,gp⟩

end
end CasselsRelations.Arith

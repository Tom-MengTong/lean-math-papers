module

public import CasselsArithmetic.LocalFiber

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Primes CasselsRelations.Frame Classical
noncomputable section

local notation "R" => ℚ_[5]
local notation "δ" => ‖(5:R)‖

theorem square_swap {K : Type} [Field K] {x y z : K}
    (e : IsSquare (x*y)) (f : IsSquare (x*z)) (n : x ≠ 0) : IsSquare (y*z) := by
  convert (e.mul f).div (show IsSquare (x*x) from ⟨x,rfl⟩) using 1
  field_simp

/-- At 5 the dominant term of the quadratic factor is either x² or b. -/
theorem line_five {a b : ℚ} [(model a b).IsElliptic] {k : R}
    (ha : ‖(a:R)‖ ≤ δ) (hb : (b:R) = 5*k^2) (u : ‖k‖ = 1) :
    scalarLine a b R := by
  have pos : 0 < δ := norm_pos_iff.mpr (by norm_num)
  have lt : δ < 1 := by simpa using (Padic.norm_p_lt_one (p := 5))
  have bn : ‖(b:R)‖ = δ := by rw [hb,norm_mul,norm_pow,u,one_pow,mul_one]
  have b0 : (b:R) ≠ 0 := norm_pos_iff.mp (by rw [bn];exact pos)
  have b5 : IsSquare ((b:R)*5) := ⟨5*k,by rw [hb];ring⟩
  intro z h
  have nz : z ≠ 0 := by obtain ⟨v,rfl,_⟩ := h;exact v.ne_zero
  rcases (hit_iff nz).mp h with e|e|⟨x,nx,hx,f⟩
  · exact Or.inl e
  · exact Or.inr (square_swap e b5 b0)
  let y := x^2+(a:R)*x+(b:R)
  have yn {w : R} (w0 : w ≠ 0) (c : ‖y-w‖ < ‖w‖) : y ≠ 0 ∧ IsSquare (y/w) :=
    ⟨norm_pos_iff.mp (by rw [Padic.norm_eq_of_norm_sub_lt_right c];exact norm_pos_iff.mpr w0),
      close_square (by decide) c⟩
  have r : IsSquare (y*z) := square_swap f hx nx
  by_cases sm : ‖x‖ < 1
  · have le : ‖x‖ ≤ δ := by
      have l := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).mpr (by simpa using sm)
      rw [show δ = (5:ℝ)⁻¹ by simpa using Padic.norm_p (p := 5)]
      simpa using l
    have m := mul_lt_of_lt_one_right pos sm
    obtain ⟨d,t⟩ := yn b0 (by
      rw [bn,show y-(b:R) = x^2+(a:R)*x by unfold y;ring]
      refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
      · rw [norm_pow,sq];exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt m
      rw [norm_mul];exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt m)
    right
    exact square_swap r (by convert t.mul b5 using 1;field_simp) d
  have le := le_of_not_gt sm
  obtain ⟨d,t⟩ := yn (pow_ne_zero 2 nx) (by
    rw [show y - x^2 = (a:R)*x+(b:R) by unfold y;ring,norm_pow]
    refine lt_of_le_of_lt (Padic.nonarchimedean _ _) (max_lt ?_ ?_)
    · rw [norm_mul,sq];exact mul_lt_mul_of_pos_right ((ha.trans_lt lt).trans_le le) (norm_pos_iff.mpr nx)
    rw [bn];exact lt.trans_le (one_le_pow₀ le))
  left
  convert r.div (t.mul (show IsSquare (x^2) from ⟨x,sq x⟩)) using 1
  field_simp

variable {r : Row} {D : ℕ} {I : Type} [Fintype I] {n : ℕ} {o : Old I}
  {L : Tail n I} {f : Site n I → ℕ}

theorem five_image (g : Good r D) {d : ℕ} (c : Certified r d) (m : D ≡ 13 [MOD 40]) :
    let _ : (Xcurve r D).IsElliptic := g.elliptic.2
    ∀ z, z ∈ (ordMap (Xcurve r D) R).range ↔
      z = 0 ∨ z = ordMap (Xcurve r D) R (localT (-2*coeffA r D) (coeffT r D) R) := by
  dsimp only
  let _ : (model (coeffA r D) (coeffB r D)).IsElliptic := g.elliptic.1
  let _ : (model (-2*coeffA r D) (coeffT r D)).IsElliptic := g.elliptic.2
  have cp (n : ℕ) (t : 5 ∣ n → 5 < 5) : Nat.Coprime 5 n :=
    (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (fun a => (by decide : ¬5 < 5) (t a))
  have nd : ‖(D:R)‖ = 1 := nat_norm (cp D (by unfold Nat.ModEq at m;omega))
  have nw := int_norm (z := r.W) (cp _ (fun t => (c.atW 5 (by decide) t).1))
  have nn := nat_norm (cp _ (fun t => (c.atN 5 (by decide) t).1))
  have m4 : ‖(4:R)‖ = 1 := by simpa using (nat_norm (p := 5) (n := 4) (by decide))
  have a : ‖(coeffA r D:R)‖ ≤ δ := by
    have eq : (coeffA r D:R) = 5 * ((2*(r.A*r.A + 2*r.A*r.B + 5*r.B*r.B):ℤ):R) * D := by
      unfold coeffA
      rw [twice_half]
      unfold halfA
      push_cast
      ring
    rw [eq,norm_mul,norm_mul,nd,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
  refine mark_only g (line_five (k := (r.W:R)^2*D) a ?_ ?_)
    (line_five (k := 4*(r.N.natAbs:R)*D) ?_ ?_ ?_)
  · unfold coeffB;push_cast;ring
  · rw [norm_mul,norm_pow,nw,nd,one_pow,one_mul]
  · push_cast
    rw [norm_mul,norm_neg]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using Padic.norm_int_le_one (p := 5) 2)).trans a
  · unfold coeffT;push_cast;ring
  · rw [norm_mul,norm_mul,m4,nn,nd,one_mul,one_mul]
end
end CasselsRelations.Arith

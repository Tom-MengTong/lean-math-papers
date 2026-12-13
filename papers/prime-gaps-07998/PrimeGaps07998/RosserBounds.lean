import PrimeGaps07998.Rosser

/-! Pointwise majorization and the exact main-term mesh. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Rosser
open Height Finset Radical
variable {n p : ℕ} {f : ℕ → ℝ} {X : ℝ}

theorem bracket (hf : ∀ p : ℕ, p.Prime → f p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) (X : ℝ) :
    mass false X n f ≤ free n f ∧ free n f ≤ mass true X n f := by
  induction n generalizing X with
  | zero => simp [mass_zero,free,small]
  | succ n ih =>
    by_cases hp : (n+1).Prime
    · have h := (hf (n+1) hp).1
      have hk : 0 ≤ free n f := prod_nonneg fun _ hi =>
        sub_nonneg.mpr (hf _ (primes n _ hi)).2
      have u := ih X
      specialize ih (X-Height.cost (n+1))
      rw [mass_add hp,mass_add hp,free_add hp]
      simp only [Bool.false_eq_true,false_and,ite_false,Bool.not_false,Bool.not_true,true_and]
      refine ⟨by linarith only [u.1,mul_le_mul_of_nonneg_left ih.2 h],?_⟩
      split
      · linarith only [u.2,mul_nonneg h hk]
      · linarith only [u.2,mul_le_mul_of_nonneg_left ih.1 h]
    · simpa only [free,mass,small_skip hp] using ih X

def density (p : ℕ) : ℝ := 1/p
def mesh (X : ℝ) (n : ℕ) := X/Height.v*V n

theorem density_pos (hp : p.Prime) : 0 < density p := by
  have := hp.pos
  unfold density; positivity

theorem V_add (h : (n+1).Prime) : V (n+1) = (1-density (n+1))*V n := by
  have hh : (1:ℝ) < ↑(n+1) := by exact_mod_cast h.one_lt
  have ht : (0:ℝ) < ↑(n+1)-1 := by linarith
  have hu : (0:ℝ) < ↑(n+1) := by linarith
  unfold V
  rw [small_add h,Z_prod,Z_prod,prod_insert (new_prime n),mul_inv]
  congr 1
  rw [density]
  field_simp
  ring

theorem V_cost (n : ℕ) : Height.cost (n+1) * V n = Height.v := by
  simp [Height.cost,V,(Z_pos (primes n)).ne']

theorem mesh_pos (n : ℕ) (h : 0 < X) : 0 < mesh X n :=
  mul_pos (div_pos h v_pos) (V_pos n)

theorem mesh_add (hp : (n+1).Prime) : mesh X (n+1) = (1-density (n+1))*mesh X n := by
  rw [mesh,mesh,V_add hp]; ring

theorem mesh_down (hp : (n+1).Prime) (h : 0 < X) : mesh X (n+1) ≤ mesh X n := by
  rw [mesh_add hp]
  exact mul_le_of_le_one_left (mesh_pos _ h).le (sub_le_self _ (density_pos hp).le)

theorem mesh_cost (n : ℕ) : mesh X n * Height.cost (n+1) = X := by
  rw [mesh,mul_assoc,mul_comm (V n),V_cost,div_mul_cancel₀ _ v_pos.ne']

theorem mesh_child (n : ℕ) :
    mesh (X-Height.cost (n+1)) n = mesh X n-1 := by
  unfold mesh
  rw [sub_div,sub_mul,div_mul_eq_mul_div,div_mul_eq_mul_div (Height.cost _),V_cost,div_self v_pos.ne']

theorem child_pos (h : 1 < mesh X n) : 0 < X-Height.cost (n+1) := by
  have u := mul_lt_mul_of_pos_right h (cost_pos (n+1))
  rw [mesh_cost,one_mul] at u
  exact sub_pos.mpr u

theorem skip_iff : X < Envelope.cutoff*Height.cost (n+1) ↔ mesh X n < Envelope.cutoff := by
  have he := mul_lt_mul_iff_left₀ (b:=mesh X n) (c:=Envelope.cutoff) (cost_pos (n+1))
  rwa [mesh_cost] at he

theorem transfer {E δ : ℝ} (hp : (n+1).Prime) (hx : 0 < X) (h : 1 < mesh X n)
    (he : (X-Height.cost (n+1))/Height.v*δ ≤ E) :
    X/Height.v*density (n+1)*δ ≤
    (mesh X n-mesh X (n+1))*(E/(mesh X n-1)) := by
  have hh := sub_pos.mpr h
  have hv := V_pos n
  have h₁ : 0 ≤ X/Height.v*density (n+1) := mul_nonneg (div_pos hx v_pos).le (density_pos hp).le
  rw [← mul_div_assoc,le_div_iff₀ hh,mesh_add hp,← mesh_child]
  unfold mesh
  linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg h₁ hv.le)]

end PrimeGaps.Rosser

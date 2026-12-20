module

public import CasselsArithmetic.MixedClasses

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace Mixed
open Delta
variable {K : Type} [Field K] [CharZero K] {X Y : WeierstrassCurve K}
    [X.IsElliptic] [Y.IsElliptic]

def volume (X : WeierstrassCurve K) [X.IsElliptic] :=
  X.torsionCoeffWeilPairing 8 (by norm_num)

theorem diag (x : X.TorsionCoeff 8) : volume X x x = 0 :=
  X.torsionCoeffWeilPairing_self _ _ _

theorem anti (x y : X.TorsionCoeff 8) : volume X y x = -volume X x y :=
  (X.neg_torsionCoeffWeilPairing _ _ _ _).symm

theorem skew (x y : X.TorsionCoeff 8) (a b c d : ℕ) :
    volume X (a • x + b • y) (c • x + d • y) =
    (a*d) • volume X x y - (b*c) • volume X x y := by
  simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
    diag,anti x y,sub_eq_add_neg,smul_neg,smul_zero,zero_add,add_zero,mul_smul]
  rw [smul_comm c b,smul_comm d a,add_comm]

local notation "e₁" => ((1,0):Plane8)
local notation "e₂" => ((0,1):Plane8)

omit [CharZero K] [X.IsElliptic] in
theorem coords (e : Plane8 ≃+ X.TorsionCoeff 8) (z : X.TorsionCoeff 8) :
    ∃ a b : ℕ, z = a • e e₁ + b • e e₂ := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective z
  refine ⟨a.val,b.val,?_⟩
  rw [← map_nsmul,← map_nsmul,← map_add]
  exact congrArg e (by ext <;> simp)

theorem primitive (e : Plane8 ≃+ X.TorsionCoeff 8) :
    (4:ℕ) • volume X (e e₁) (e e₂) ≠ 0 := by
  intro i
  have n : (4:ℕ) • e e₁ ≠ 0 := by
    rw [← map_nsmul]
    exact fun q => (by decide : (4:ℕ) • e₁ ≠ 0) (e.injective (q.trans (map_zero e).symm))
  apply n
  apply X.torsionCoeffWeilPairing_nondegenerate 8 (by norm_num)
  intro z
  change volume X ((4:ℕ) • e e₁) z = 0
  obtain ⟨a,b,rfl⟩ := coords e z
  rw [map_nsmul,AddMonoidHom.nsmul_apply,map_add,map_nsmul,map_nsmul,diag,smul_zero,
    zero_add,smul_comm,i,smul_zero]

theorem generator (e : Plane8 ≃+ X.TorsionCoeff 8) (y : KummerCoeff K 8) :
    ∃ n : ℕ, y = n • volume X (e e₁) (e e₂) := by
  let f : KummerCoeff K 8 ≃+ ZMod 8 := kummerCoeffAddEquivZMod (by norm_num)
  have non : (4:ℕ) • f (volume X (e e₁) (e e₂)) ≠ 0 := by
    rw [← map_nsmul]
    exact fun q => primitive e (f.injective (q.trans (map_zero f).symm))
  have h : ∀ x z : ZMod 8, (4:ℕ) • x ≠ 0 → ∃ n : Fin 8, z = n.val • x := by decide
  obtain ⟨n,p⟩ := h _ (f y) non
  exact ⟨n.val,f.injective (by rw [map_nsmul]; exact p)⟩

theorem multiplier (e : Plane8 ≃+ X.TorsionCoeff 8)
    (f : X.TorsionCoeff 8 ≃+ Y.TorsionCoeff 8) :
    ∃ n : ℕ, ∀ x y, volume X x y = n • volume Y (f x) (f y) := by
  obtain ⟨n,u⟩ := generator (e.trans f) (volume X (e e₁) (e e₂))
  refine ⟨n,fun x y => ?_⟩
  obtain ⟨a,b,rfl⟩ := coords e x
  obtain ⟨c,d,rfl⟩ := coords e y
  simp only [map_add f,map_nsmul f,skew,u,AddEquiv.trans_apply,smul_sub]
  rw [smul_comm n (a*d),smul_comm n (b*c)]

theorem volume_action {m : Mark X Y} (M : Eight m) (e : Plane8 ≃+ X.TorsionCoeff 8)
    (σ : AbsoluteGaloisGroup K) (x y : X.TorsionCoeff 8) :
    volume X (M.action σ x) (M.action σ y) = σ • volume X x y := by
  obtain ⟨n,q⟩ := multiplier e M.A
  rw [q,q x y,show M.A (M.action σ x) = σ • M.A x from M.A.apply_symm_apply _,
    show M.A (M.action σ y) = σ • M.A y from M.A.apply_symm_apply _,smul_comm σ n]
  exact congrArg (fun z => n • z) (Y.torsionCoeffWeilPairing_smul 8 _ σ _ _)

end Mixed
end
end CasselsRelations.Arith

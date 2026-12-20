module

public import CasselsArithmetic.LocalEightRadical

@[expose] public section
namespace CasselsRelations.Arith
open WeierstrassCurve WeierstrassCurve.Affine Classical
noncomputable section
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace LocalEight
open Primes CasselsRelations.Frame Delta ResiduePair
variable {p : ℕ} [pp : Fact p.Prime]
local notation "K" => ℚ_[p]
variable (τ : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure ℚ_[p])
    {s : AbsoluteGaloisGroup ℚ_[p]} (h : 2 < p) (n : ¬p ∣ 5) (k : Tame (p := p) s)
local notation "σ" => absoluteGaloisGroupMap τ s
variable {r : Row} {D : ℕ} {g : Closure} (hg : g^2 = 5)

include h n hg in
theorem unramified (a : s ∈ inert ℚ_[p]) :
    σ g = g ∧ σ (radU 1 g) = radU 1 g ∧ σ (radV 1 g) = radV 1 g := by
  have f : σ g = g := quiet τ (a := 5) (by simpa using hg) h
    (pp.out.coprime_iff_not_dvd.mpr n) a
  have nv : ¬ p ∣ 2 := fun b => (not_le.mpr h) (Nat.le_of_dvd (by decide) b)
  have v : Good base 1 := ⟨by decide,by decide,by decide⟩
  let _ : (Xcurve base 1).IsElliptic := v.elliptic.2
  obtain ⟨u,z⟩ := good (r := base) nv n (show ¬p ∣ 1 from pp.out.not_dvd_one)
    (show ¬p ∣ 1 from pp.out.not_dvd_one) (D := 1) pp.out.not_dvd_one
  have w := roots (rad_data v hg) (good_fixed _ τ nv a _) (by
    rw [first_sq _ _ hg]
    simp [targetX,map_ofNat,f])
  refine ⟨f,?_⟩
  norm_num [first,second,base,Row.A,Row.B,Row.W] at w
  exact w

variable (m : Squarefree D) (l : p ∣ D) [(Xcurve r D).IsElliptic] (a : Good r D)
include h n k m l in
theorem negate_half : σ • (rad_data a hg).lift4 = -(rad_data a hg).lift4 := by
  obtain ⟨f,i,j⟩ := unramified τ h n hg k.1
  obtain ⟨z,w⟩ := IsAlgClosed.exists_pow_nat_eq (D:Closure) (by decide : 0 < 2)
  have q := twist_sign τ w h m l k
  have x : σ (radU D g) = -radU D g := signs (by rw [radU_sq,radU_sq];simp) w i q
  have y : σ (radV D g) = -radV D g := signs (by rw [radV_sq,radV_sq];simp [mul_comm]) w j q
  rw [(rad_data a hg).lift4_map (rad_data a hg).both σ
    (by simp [first,x,f]) (by simp [second,y]),(rad_data a hg).lift4_neg]

include τ h n k m l hg a in
theorem negate (x : ((Xcurve r D)⁄K).TorsionCoeff 4) : s • x = -x := by
  obtain ⟨z,rfl⟩ := (atFour τ (Xcurve r D)).surjective x
  have e : s • atFour τ (Xcurve r D) z = atFour τ (Xcurve r D) (σ • z) :=
    ((Xcurve r D).torsionCoeffBaseChange_smul τ 4 s z).symm
  rw [e,← map_neg]
  apply congrArg (atFour τ (Xcurve r D))
  let f := markedBasis a hg
  obtain ⟨⟨i,j⟩,rfl⟩ := f.equiv.surjective z
  change σ • f.matrix (i,j) = -f.matrix (i,j)
  have z : f.matrix (i,j) = i.val • f.x + j.val • f.y := by simpa using f.at_nat i.val j.val
  have u : σ • f.x = -f.x := negate_half τ h n k hg m l a
  have v : σ • f.y = -f.y := negate_half τ h n k (opposite_label hg) m l a
  rw [z,smul_add,smul_comm σ i.val,smul_comm σ j.val,u,v,smul_neg,smul_neg,neg_add]

end LocalEight
end
end CasselsRelations.Arith

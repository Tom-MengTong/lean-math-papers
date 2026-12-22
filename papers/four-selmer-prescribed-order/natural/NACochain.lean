import NYKummer
import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic

/-! No quotient ambiguity. For quadratic characters every continuous
one-cocycle is a homomorphism and all coboundaries vanish. -/
open TauCeti TauCeti.ContCohomology
noncomputable section
namespace FourSelmer.Character

variable (K : Type) [Field K]

abbrev Z := Z1 (AbsoluteGaloisGroup K) (KummerCoeff K 2)
abbrev homs := {f : AbsoluteGaloisGroup K → KummerCoeff K 2 //
  Continuous f ∧ ∀ σ τ, f (σ*τ) = f σ + f τ}

lemma cocycle_iff (f : AbsoluteGaloisGroup K → KummerCoeff K 2) :
    f ∈ Z K ↔ Continuous f ∧ ∀ σ τ, f (σ*τ)=f σ+f τ := by
  rw [Z,mem_Z1_iff,groupCohomology.IsCocycle₁]
  refine and_congr_right fun _ => forall_congr' fun σ => forall_congr' fun τ => ?_
  rw [mu2_smul_eq_self,add_comm]

def uniqueCocycle : Z K ≃ X K := by
  refine Equiv.ofBijective ⇑(H1pi (AbsoluteGaloisGroup K) (KummerCoeff K 2)) ?_
  refine ⟨fun x y t => ?_, QuotientAddGroup.mk_surjective⟩
  have e := mem_B1_iff.mp (H1pi_eq_iff.mp t)
  obtain ⟨a,h⟩ := e
  apply Subtype.ext
  funext σ
  have p := h σ
  rw [mu2_smul_eq_self,sub_self,Pi.sub_apply] at p
  exact sub_eq_zero.mp p.symm

def characters : X K ≃ homs K :=
  (uniqueCocycle K).symm.trans
    ⟨fun z => ⟨z.val,(cocycle_iff K z.val).mp z.property⟩,
     fun f => ⟨f.val,(cocycle_iff K f.val).mpr f.property⟩,fun _ => rfl,fun _ => rfl⟩

def eval (χ : X K) := (characters K χ).val

theorem eval_mk (z : Z K) :
    eval K (H1pi (AbsoluteGaloisGroup K) (KummerCoeff K 2) z) = z.val := by
  change ((uniqueCocycle K).symm (uniqueCocycle K z)).val = _
  rw [Equiv.symm_apply_apply]

variable [CharZero K]

lemma eval_root {d : ℤ} (hd : d≠0) {r : SeparableClosure K}
    (e : r^2 = algebraMap K _ (d:K)) (σ : AbsoluteGaloisGroup K) :
    eval K (ofInt K hd) σ = 0 ↔ σ r=r := by
  have s : r ≠ 0 := by
    rintro rfl
    have g : algebraMap K (SeparableClosure K) (d:K) ≠ 0 :=
      (map_ne_zero _).mpr (Int.cast_ne_zero.mpr hd)
    exact g (by rw [←e];simp)
  let u := Units.mk0 r s
  have a : u^2 = Units.map (algebraMap K (SeparableClosure K)).toMonoidHom (integer K hd) :=
    Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)
  have j : ofInt K hd = kummerCocycleClass a := kummerMap_eq_kummerCocycleClass (two K) a
  rw [j,kummerCocycleClass_def,eval_mk]
  change kummerCocycle a σ = 0 ↔ _
  rw [kummerCocycle_eq_zero_iff]
  exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩

#print axioms characters
#print axioms eval_root
end FourSelmer.Character

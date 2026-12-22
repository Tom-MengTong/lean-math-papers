import ZTAxes

/-! Reconstruction applies on H¹, before imposing Selmer conditions. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology
namespace FourSelmer.Patch
open Plane
variable {K : Type} [Field K] [CharZero K] {X : WeierstrassCurve K} [X.IsElliptic]
local notation "G" => AbsoluteGaloisGroup K
local notation "M" => KummerCoeff K 2
local notation "V" => X.TorsionCoeff 2
variable (D : Flat X)

def Flat.insert (D : Flat X) (j : M →+ M × M) : M →+[G] V where
  toAddMonoidHom := D.grid.symm.toAddMonoidHom.comp j
  map_smul' s v := by rw [D.fixed,unit_fixed]

def Flat.put (D : Flat X) (j : M →+ M × M) : ScalarH K →+ Coh X 2 :=
  explicitCoeff1 G M (D.insert j) continuous_of_discreteTopology

theorem Flat.extract_put (x : V) (j : M →+ M × M) (c : ScalarH K) (m : ℕ)
    (h : ∀ a, D.project x (D.insert j a) = m • a) :
    D.extract x (D.put j c) = m • c := by
  unfold Flat.extract Flat.put tests
  rw [←AddMonoidHom.comp_apply,←explicitCoeff1_comp]
  exact explicitCoeff1_eq_nsmul G M _ _ h c

def Flat.merge (D : Flat X) (a b : ScalarH K) : Coh X 2 :=
  D.put (AddMonoidHom.inl _ _) a + D.put (AddMonoidHom.inr _ _) b

theorem Flat.coordinates (a b : ScalarH K) :
    D.extract D.a (D.merge a b) = a ∧ D.extract D.b (D.merge a b) = b := by
  have e (j : M →+ M × M) (x : M) :
      (D.project D.a (D.insert j x), D.project D.b (D.insert j x)) = j x :=
    D.grid.apply_symm_apply (j x)
  constructor
  · unfold Flat.merge
    rw [map_add,D.extract_put _ _ _ 1 (fun x => by
          rw [one_smul]; exact congrArg Prod.fst (e (AddMonoidHom.inl _ _) x)),
        D.extract_put _ _ _ 0 (fun x => by
          rw [zero_smul]; exact congrArg Prod.fst (e (AddMonoidHom.inr _ _) x)),
        one_smul,zero_smul,add_zero]
  unfold Flat.merge
  rw [map_add,D.extract_put _ _ _ 0 (fun x => by
        rw [zero_smul]; exact congrArg Prod.snd (e (AddMonoidHom.inl _ _) x)),
      D.extract_put _ _ _ 1 (fun x => by
        rw [one_smul]; exact congrArg Prod.snd (e (AddMonoidHom.inr _ _) x)),
      zero_smul,one_smul,zero_add]

def Flat.read (D : Flat X) : Coh X 2 ≃+ ScalarH K × ScalarH K :=
  AddEquiv.ofBijective ((D.extract D.a).prod (D.extract D.b)) (by
    refine ⟨fun _ _ e => D.separates _ _ (congrArg Prod.fst e) (congrArg Prod.snd e),?_⟩
    rintro ⟨a,b⟩
    exact ⟨D.merge a b,Prod.ext (D.coordinates a b).1 (D.coordinates a b).2⟩)

include D in
theorem Flat.card : Nat.card (Coh X 2) = Nat.card (ScalarH K)^2 := by
  rw [Nat.card_congr D.read.toEquiv,Nat.card_prod,pow_two]

#print axioms Flat.coordinates
#print axioms Flat.card
end FourSelmer.Patch

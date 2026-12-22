import ZTLocal
import CasselsArithmetic.MiddlePatchReplace
import CasselsArithmetic.BinaryCountCover

/-! A finite symmetric table includes the real sign. Its null condition
for a confined tuple is exactly the global sum of the local invariants. -/
noncomputable section
open WeierstrassCurve CasselsRelations.Arith Classical
open TauCeti ContCohomology TauCeti.ClassFieldTheory
namespace FourSelmer.Patch
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option synthInstance.maxHeartbeats 150000
open Delta Plane LiftFour QuotientAddGroup MiddlePatch
local notation "F" => ZMod 2
local notation "ι" => ZMod.toRatAddCircle 2
variable (X : WeierstrassCurve ℚ) [X.IsElliptic] (ρ : Places) (P : Finset Nat.Primes)
local notation "A" => X.selmerGroup (L:=Loc) ρ 2

abbrev Table (X : WeierstrassCurve ℚ) [X.IsElliptic] (P : Finset Nat.Primes) :=
  Slot X .real × (∀ p : ↥P, Slot X (fp p.val))

def finiteRead : (∀ p : ↥P, Slot X (fp p.val)) →+ (A →+ F) :=
  @BinaryCount.combine ↥P inferInstance (fun p : ↥P => Slot X (fp p.val))
    (fun _ => inferInstance) ↥A inferInstance (fun i : ↥P => component X ρ (fp i.val))

def read : Table X P →+ (A →+ F) :=
  AddMonoidHom.mk' (fun x => component X ρ .real x.1 + finiteRead X ρ P x.2)
    (fun x y => by rw [Prod.fst_add,Prod.snd_add,map_add,map_add,add_add_add_comm])

def pack (w : Errors X) : Table X P :=
  (forget X .real (w .real),fun i => forget X (fp i.val) (w (fp i.val)))

def confined (w : Errors X) : Prop :=
  ∀ p : Nat.Primes, p ∉ P → w (fp p) ∈ (ordMap X (Loc (fp p))).range

theorem two (x : Table X P) : (2:ℕ) • x = 0 :=
  Prod.ext (killed X .real x.1) (funext fun i => killed X (fp i.val) (x.2 i))

theorem separates
    (enough : ∀ y : A, (∀ p ∈ P, X.torsionRes (ρ (fp p)) 2 y.val = 0) → y = 0)
    (y : A) (k : ∀ w, read X ρ P w y = 0) : y = 0 := by
  apply enough y
  intro p hp
  have b : ∀ w, finiteRead X ρ P w y = 0 := by
    intro w
    have g := k (0,w)
    change (component X ρ .real 0 + finiteRead X ρ P w) y = 0 at g
    rwa [map_zero,zero_add] at g
  exact detects X ρ p y
    (@BinaryCount.combine_one ↥P inferInstance (fun p : ↥P => Slot X (fp p.val))
      (fun _ => inferInstance) ↥A inferInstance (fun i : ↥P => component X ρ (fp i.val)) y b ⟨p,hp⟩)

theorem at_kummer (w : Errors X) (y : A) (v : CasselsRelations.Arith.Place)
    (e : w v ∈ (ordMap X (Loc v)).range) : cups X ρ w y.val v = 0 :=
  weil_kummer_zero (X⁄(Loc v)) 2 (two_unit (Loc v)) e
    ((X.mem_selmerGroup_iff_forall_torsionRes_mem_range_kummerMap
      (L := Loc) ρ (two_unit ℚ)).mp y.property v)

private theorem sum_value (c : MS.LocalBr) (a : F) (f : ↥P → F)
    (real_eq : ι a = Delta.infinity (c .real))
    (finite_eq : ∀ i : ↥P, ι (f i) = MS.finiteInv c i.val)
    (off : ∀ p, p ∉ P → c (fp p) = 0) :
    Delta.total c = ι (a + ∑ i, f i) := by
  unfold Delta.total
  rw [finsum_eq_sum_of_support_subset _ (s:=P) (by
    intro p hp
    by_contra n
    exact hp ((ExactSum.finite_zero c p).mpr (off p n)))]
  rw [map_add,real_eq,map_sum,← Finset.sum_attach P (MS.finiteInv c)]
  exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => (finite_eq i).symm))

theorem total_read (w : Errors X) (h : confined X P w) (y : A) :
    total (cups X ρ w y.val) = ι (read X ρ P (pack X P w) y) := by
  change _ = ι (component X ρ .real (forget X .real (w .real)) y +
    finiteRead X ρ P (pack X P w).2 y)
  rw [finiteRead,BinaryCount.combine_apply]
  apply sum_value
  · exact component_spec X ρ .real (w .real) y
  · exact fun i => component_spec X ρ (fp i.val) (w (fp i.val)) y
  exact fun p n => at_kummer X ρ _ y _ (h p n)

theorem silent (w : Errors X) (h : confined X P w) (e : Orthogonal ρ w) :
    read X ρ P (pack X P w) = 0 := by
  apply AddMonoidHom.ext
  intro y
  apply ZMod.toRatAddCircle_injective 2
  rw [← total_read X ρ P _ h,e y,AddMonoidHom.zero_apply,map_zero]

theorem slot_sub (v : CasselsRelations.Arith.Place)
    (a b : Coh (X⁄(Loc v)) 2) (e : forget X v a = forget X v b) :
    a - b ∈ (ordMap X (Loc v)).range := by
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (map_sub (forget X v) a b).trans (sub_eq_zero.mpr e)

theorem same (w u : Errors X) (h : confined X P w) (k : confined X P u)
    (e : pack X P w = pack X P u) : Same w u := by
  rintro (_|⟨p,hp⟩)
  · exact slot_sub X .real _ _ (congrArg Prod.fst e)
  let q : Nat.Primes := ⟨p,hp⟩
  by_cases i : q ∈ P
  · exact slot_sub X (fp q) _ _ (congrFun (congrArg Prod.snd e) ⟨q,i⟩)
  exact AddSubgroup.sub_mem _ (h q i) (k q i)

#print axioms separates
#print axioms total_read
#print axioms same
end FourSelmer.Patch

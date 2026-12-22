import ZVSite

/-! On the subgroup where the source square root is fixed, each
coordinate of the discrepancy between Kummer and global lifts reads
a tangent times the same factor -(v+w). This includes the split chart. -/
noncomputable section
open TauCeti ContCohomology WeierstrassCurve CasselsRelations.Arith
namespace FourSelmer.Bridge
open Delta Mixed Classical
variable {K : Type} [Field K] [CharZero K]
local notation "G" => AbsoluteGaloisGroup K
local notation "L" => SeparableClosure K

def tangent (s m a b u v t : L) : L := a*u - s^2*b*v - m*t

variable {s m n u v w t a b : SeparableClosure K}

theorem SamplePoint.line (r : SamplePoint s m n u v w t) (k : v+w ≠ 0)
    (d : NormDatum s m a b) (hn : m ≠ 0) (nz : s ≠ 0)
    (p : tangent s m a b u v t ≠ 0) (g : G) (h : g s = s) (j : Bit)
    (z : Sees (K:=K) g (factor s u v w t*gamma s a b m) j) :
    Sees (K:=K) g (-(v+w)*tangent s m a b u v t) j := by
  have mn : g m = m := by
    rw [←d.norm,map_sub,map_mul,map_pow,map_pow,map_pow,d.first,d.second,h]
  have kt : g t = t := r.chart.elim (fun l => by rw [l,map_one])
    (fun l => by rw [l.1,map_zero])
  have fixed : g (tangent s m a b u v t) = tangent s m a b u v t := by
    simp only [tangent,map_sub,map_mul,map_pow,r.fu g,r.fv g,kt,h,d.first,d.second,mn]
  have q := mul_ne_zero (r.factor_ne nz k hn) (gamma_ne d.norm hn nz)
  rcases r.chart with l|⟨l,f,y,i⟩
  · refine z.line q (q:=s*(u+s*v-t*(a+s*b))/t) ?_ fixed p ?_
    · have c := affine d.norm r.left hn w
      simpa only [l,one_pow,div_one,factor,ite_eq_right one_ne_zero,tangent] using c
    simp only [map_div₀,map_sub,map_add,map_mul,h,r.fu g,r.fv g,d.first,d.second,kt]
  refine z.line q (q:=s) ?_ fixed p h
  rw [tangent,f,y,i,l,factor,ite_eq_left rfl,one_mul,mul_zero,sub_zero,mul_one,
    infinity d.norm hn,one_add_one_eq_two]

theorem test_third {X : WeierstrassCurve K} [X.IsElliptic] {T U V : X.TorsionCoeff 2}
    (hT : T ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (a : T ≠ U) (b : T ≠ V) (c : U ≠ V) (x : X.TorsionCoeff 2) :
    test hU x + test hV x = test hT x := by
  have t := Twist.span_four (X.natCard_torsionCoeff (two_unit K))
    (two_zero _) hU hV c x
  have e := (test_ker hU U).mpr (Or.inr rfl)
  have f := (test_ker hV V).mpr (Or.inr rfl)
  have k := test_ne hV hU c
  have l := test_ne hU hV c.symm
  have m := test_ne hT hU a.symm
  have n := test_ne hT hV b.symm
  rcases t with rfl|rfl|rfl|rfl <;> simp [e,f,k,l,m,n]

#print axioms SamplePoint.line
#print axioms test_third
end FourSelmer.Bridge

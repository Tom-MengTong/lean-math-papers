import TwistChain
import PeriodCenter

open Finset
noncomputable section
namespace FourSelmer.Signs
variable {Z h d : ℕ} {Q : Finset ℕ} {L : ℝ} {l k : ℤ}

def residue (l k : ℤ) (d : ℕ) (x : ZMod d) := scoreAt l k d x.val

theorem chain_twist (hq : Pool Z Q)
    (ha : ∀ q ∈ Q, (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ L ≤ q)
    (hd : d ∈ twists (2*h) Q) :
    Chain L d (2*h) (residue l k d) ∧ ∀ n : ℕ, residue l k d n = scoreAt l k d n := by
  have : NeZero d := ⟨(twist_pos hq hd).ne'⟩
  have hs : d.primeFactors ⊆ Q := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
    rw [primeFactors_twist hq hs]
    exact fun _ hm => ((mem_tuples _ _ _).mp hs).2.1 _ (List.mem_toFinset.mp hm)
  have he : modulus d.primeFactors = d := by
    obtain ⟨s,hmem,rfl⟩ := mem_image.mp hd
    rw [primeFactors_twist hq hmem]
    rfl
  have hh := chain_prod hq hs ha
  rw [he,twist_omega hq hd] at hh
  obtain ⟨z,hz,hv⟩ := hh
  have he' : residue l k d = z := by
    funext x
    simpa only [residue, scoreAt, ZMod.natCast_zmod_val] using (hv x.val).symm
  rw [he']
  exact ⟨hz,hv⟩

theorem twist_mean (hq : Pool Z Q) (hp : 0 < L)
    (ha : ∀ q ∈ Q, (l:ZMod q) ≠ 0 ∧ (k:ZMod q) ≠ 0 ∧ L ≤ q)
    (hd : d ∈ twists (2*h) Q) (t : ℕ) (u : ℕ → ℕ → ℂ) (hu : ∀ r n, ‖u r n‖ ≤ 1) :
    ‖Period.mean d (fun x => test t u (residue l k d x)) - target h t u‖ ≤ 5*(2*h:ℕ)/L := by
  let _ : NeZero d := ⟨(twist_pos hq hd).ne'⟩
  rw [Period.mean,dite_eq_right (NeZero.ne d)]
  exact crt_binom hp (chain_twist hq ha hd).1 t u hu
#print axioms chain_twist
#print axioms twist_mean
end FourSelmer.Signs

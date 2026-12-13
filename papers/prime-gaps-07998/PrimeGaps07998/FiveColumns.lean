import PrimeGaps07998.Quadratic

/-!
# CROSS §§3–4. Fifteen finite entries, with explicit perturbations

This module proves the algebraic part of (C). Each hypothesis below is
one-sided in precisely the direction needed by the final cost. The mixed
moments iE and zW cancel without a size bound. In particular, no limit
for the moving smooth shell is assumed.
-/
noncomputable section
namespace PrimeGaps

def β : ℝ := 999999 / 1000000
def c : ℝ := 800001 / 1000000
def b : ℝ := β - c
def H : ℝ := 2055 / 10000
def δ : ℝ := H - 1 / 5
def v : ℝ := b ^ 2 / 2
def dE : ℝ := 7 / 18000
def baseBound : ℝ := 960001 / 1000000
def saveW : ℝ := 69432 / 100000000
def saveE : ℝ := 431 / 1000000
def costBound : ℝ := 95887568 / 100000000
def costCap : ℝ := 9589 / 10000

def unitCol : Column := fun n => if n = 1 then 1 else 0

structure Columns where
  A : Column
  V : Column
  E : Column
  W : Column

def Columns.U (C : Columns) : Column := C.A - C.V
def Columns.base (C : Columns) : Column := unitCol - β⁻¹ • C.U
def Columns.total (C : Columns) : Column := C.base - C.W + C.E

/-- The shell depends on M. No signs are imposed on the nuisance terms. -/
structure Moments where
  m : ℝ
  X : ℝ
  S : ℝ
  iE : ℝ
  zW : ℝ

/-- A sufficient one-sided version of the full upper triangle. The WW entry
uses x ≥ 1/5 throughout W. The EW entry must be a lower bound. -/
structure Table (N : ℕ) (L : ℝ) (C : Columns) (p : Moments) (ε : ℝ) : Prop where
  ee : cost N L unitCol unitCol ≤ 1 + ε
  eA : (1 - β) * b + v - ε ≤ cost N L unitCol C.A
  eV : cost N L unitCol C.V ≤ -v + ε
  eE : cost N L unitCol C.E ≤ -dE + ε
  eW : (1 - β) * p.m + p.X - ε ≤ cost N L unitCol C.W
  AA : cost N L C.A C.A ≤ (1 - β) * β * b + v + ε
  AV : (1 - β) * v - ε ≤ cost N L C.A C.V
  AE : (1 - β) * dE + p.iE - ε ≤ cost N L C.A C.E
  AW : cost N L C.A C.W ≤ (1 - β) * p.S + p.zW + ε
  VV : cost N L C.V C.V ≤ v + ε
  VE : cost N L C.V C.E ≤ -b * dE + p.iE + ε
  VW : -b * p.S + p.zW - ε ≤ cost N L C.V C.W
  EE : cost N L C.E C.E ≤ 128 / 100 * dE + ε
  EW : -δ * dE - ε ≤ cost N L C.E C.W
  WW : cost N L C.W C.W ≤ (β - 1 / 5 + 2 * δ) * ((1 - β) * p.m + p.X) + ε

structure Shell (p : Moments) (ε : ℝ) : Prop where
  nonneg : 0 ≤ p.m
  mass : 4 / 5 * δ - ε ≤ p.m
  support : 1 / 5 * p.m ≤ p.X
  neighbours : p.S ≤ p.X

variable {N : ℕ} {L : ℝ} {C : Columns} {p : Moments} {ε : ℝ}

theorem Table.eU (h : Table N L C p ε) :
    b * (1 - c) - 2 * ε ≤ cost N L unitCol C.U := by
  rw [Columns.U, cost.sub_right]
  have h₁ := h.eA
  have h₂ := h.eV
  unfold v b at *
  linarith only [h₁, h₂]

theorem Table.UU (h : Table N L C p ε) :
    cost N L C.U C.U ≤ β * b * (1 - c) + 4 * ε := by
  rw [Columns.U, cost.sub_left, cost.sub_right, cost.sub_right, cost.symm N L C.V C.A]
  have h₁ := h.AA
  have h₂ := h.AV
  have h₃ := h.VV
  unfold v b at *
  linarith only [h₁, h₂, h₃]

theorem Table.UE (h : Table N L C p ε) :
    (1 - c) * dE - 2 * ε ≤ cost N L C.U C.E := by
  rw [Columns.U, cost.sub_left]
  have h₁ := h.AE
  have h₂ := h.VE
  unfold b at h₂
  linarith only [h₁, h₂]

theorem Table.UW (h : Table N L C p ε) :
    cost N L C.U C.W ≤ (1 - c) * p.S + 2 * ε := by
  rw [Columns.U, cost.sub_left]
  have h₁ := h.AW
  have h₂ := h.VW
  unfold b at h₂
  linarith only [h₁, h₂]

theorem Table.base_le (h : Table N L C p ε) (hε : 0 ≤ ε) :
    cost N L C.base C.base ≤ baseBound + 10 * ε := by
  rw [Columns.base, cost.sub_left, cost.sub_right, cost.sub_right,
      cost.smul_right, cost.smul_left, cost.smul_left, cost.smul_right,
      cost.symm N L C.U unitCol]
  have h₁ := h.eU
  have h₂ := h.UU
  norm_num [baseBound, b, c, β] at h₁ h₂ ⊢
  linarith only [h.ee, h₁, h₂, hε]

theorem Table.saving_W (h : Table N L C p ε) (s : Shell p ε) (hε : 0 ≤ ε) :
    saveW - 9 * ε ≤ 2 * cost N L C.base C.W - cost N L C.W C.W := by
  rw [Columns.base, cost.sub_left, cost.smul_left]
  have h₁ := h.eW
  have h₂ := h.UW
  have h₃ := h.WW
  have hm := s.mass
  norm_num [saveW, c, β, δ, H] at h₁ h₂ h₃ hm ⊢
  linarith only [h₁, h₂, h₃, hm, s.nonneg, s.support, s.neighbours, hε]

theorem Table.saving_E (h : Table N L C p ε) (hε : 0 ≤ ε) :
    saveE - 10 * ε ≤ -2 * cost N L C.base C.E + 2 * cost N L C.E C.W -
      cost N L C.E C.E := by
  rw [Columns.base, cost.sub_left, cost.smul_left]
  have h₁ := h.eE
  have h₂ := h.UE
  have h₃ := h.EW
  have h₄ := h.EE
  norm_num [saveE, c, β, δ, H, dE] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁, h₂, h₃, h₄, hε]

theorem total_identity (N : ℕ) (L : ℝ) (C : Columns) :
    cost N L C.total C.total = cost N L C.base C.base -
      (2 * cost N L C.base C.W - cost N L C.W C.W) -
      (-2 * cost N L C.base C.E + 2 * cost N L C.E C.W - cost N L C.E C.E) := by
  simp only [Columns.total, cost.add_left, cost.add_right, cost.sub_left, cost.sub_right]
  rw [cost.symm N L C.W C.base, cost.symm N L C.E C.base, cost.symm N L C.W C.E]
  ring

/-- A finite-n quantitative form, with only one common absolute error. -/
theorem Table.bound (h : Table N L C p ε) (s : Shell p ε) (hε : 0 ≤ ε) :
    cost N L C.total C.total ≤ costBound + 29 * ε := by
  rw [total_identity]
  have hsum : baseBound - saveW - saveE = costBound := by
    norm_num [baseBound, saveW, saveE, costBound]
  linarith only [h.base_le hε, h.saving_W s hε, h.saving_E hε, hsum]

theorem Table.strict_cap (h : Table N L C p ε) (s : Shell p ε) (hε : 0 ≤ ε)
    (he : ε ≤ 8 / 10000000) : cost N L C.total C.total < costCap := by
  apply lt_of_le_of_lt (h.bound s hε)
  unfold costBound costCap
  linarith

theorem costBound_lt_costCap : costBound < costCap := by
  norm_num [costBound, costCap]

end PrimeGaps

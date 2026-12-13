import PrimeGaps07998.PotentialEnd

/-! Glue the polynomial and tail bounds for the sieve on an arbitrary
real mesh. The small drop of A at 3 has the favourable sign. -/
noncomputable section
set_option autoImplicit false
namespace PrimeGaps.Envelope
variable {b w j : ℝ}

def piece (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x < c then f x else g x
def A := piece 3 (fun t => C-t) (piece 4 (fun t => A3 (4-t))
  (piece 5 (fun t => A4 (5-t)) T))
def B := piece 3 (fun t => B2 (3-t)) (piece 4 (fun t => B3 (4-t))
  (piece 5 (fun t => B4 (5-t)) T))

theorem A_nn (x : ℝ) : 0 ≤ A x := by
  unfold A piece
  split_ifs with h g k
  · unfold C; linarith
  · exact A3_nn (by linarith)
  · exact A4_nn (by linarith)
  · exact T_nn (by linarith)

theorem B_nn (x : ℝ) : 0 ≤ B x := by
  unfold B piece
  split_ifs with h g k
  · exact B2_nn (by linarith)
  · exact B3_nn (by linarith)
  · exact B4_nn (by linarith)
  · exact T_nn (by linarith)

theorem A_small {x : ℝ} (hx : x ≤ 3) : A x ≤ C-x := by
  rcases hx.eq_or_lt with rfl|h
  · norm_num [A,piece,C,A3]
  · simp [A,piece,h]

def Rate (f : ℝ → ℝ) (j b w : ℝ) : Prop :=
  ∀ a t, j ≤ a → a ≤ t → t ≤ b → (t-a)*w ≤ f a-f t

theorem join {c : ℝ} {f g : ℝ → ℝ} (hc : g c ≤ f c)
    (hl : Rate f j (min c b) w) (hr : Rate g c b w) : Rate (piece c f g) j b w := by
  intro a t ha hat ht
  apply glue (f:=f) (g:=g) hat hc
  · exact fun r s ar rs st sc => hl r s (ha.trans ar) rs (le_min sc (st.trans ht))
  · exact fun r s _ rs st cr => hr r s cr rs (st.trans ht)

def Enough (s : ℝ → ℝ) (j c b w : ℝ) :=
  ∀ t, j ≤ t → t ≤ c → t ≤ b → w ≤ s (c-t)

theorem poly {c : ℝ} {f s : ℝ → ℝ}
    (hf : ∀ {x y}, 0 ≤ x → x ≤ y → (y-x)*s x ≤ f y-f x)
    (hs : Enough s j c b w) : Rate (fun t => f (c-t)) j (min c b) w := by
  intro a t ha hat ht
  obtain ⟨htc,htb⟩ := le_min_iff.mp ht
  have he := hf (sub_nonneg.mpr htc) (sub_le_sub_left hat c)
  rw [show c-a-(c-t) = t-a by ring] at he
  exact (mul_le_mul_of_nonneg_left (hs t (ha.trans hat) htc htb)
    (sub_nonneg.mpr hat)).trans he

theorem tail_rate (hs : ∀ t, 5 ≤ t → t ≤ b → w ≤ sT t) :
    Rate T 5 b w := by
  intro a t ha hat ht
  exact (mul_le_mul_of_nonneg_left (hs t (ha.trans hat) ht)
    (sub_nonneg.mpr hat)).trans (T_step (by linarith) hat)

theorem rate_A (h : w ≤ 1) (h₃ : Enough sA3 3 4 b w) (h₄ : Enough sA4 4 5 b w)
    (h₅ : ∀ t, 5 ≤ t → t ≤ b → w ≤ sT t) : Rate A 0 b w := by
  unfold A
  refine join (by norm_num [piece,C,A3]) ?_ (join (by norm_num [piece,A3,A4])
    (poly A3_step h₃) (join (by norm_num [T,A4]) (poly A4_step h₄) (tail_rate h₅)))
  intro a t _ hat _
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hat)]

theorem rate_B (h₂ : Enough sB2 2 3 b w) (h₃ : Enough sB3 3 4 b w)
    (h₄ : Enough sB4 4 5 b w)
    (h₅ : ∀ t, 5 ≤ t → t ≤ b → w ≤ sT t) : Rate B 2 b w := by
  unfold B
  exact join (by norm_num [piece,B2,B3]) (poly B2_step h₂)
    (join (by norm_num [piece,B3,B4]) (poly B3_step h₃)
      (join (by norm_num [T,B4]) (poly B4_step h₄) (tail_rate h₅)))

theorem A_anti {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : A b ≤ A a := by
  have h := rate_A (b:=b) zero_le_one
    (fun _ _ ht _ => sA3_nn (sub_nonneg.mpr ht))
    (fun _ _ ht _ => sA4_nn (sub_nonneg.mpr ht))
    (fun _ ht _ => sT_nn (by linarith)) a b ha hab le_rfl
  linarith

theorem B_anti {a : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : B b ≤ B a := by
  have h := rate_B (b:=b) (w:=0)
    (fun _ _ ht _ => sB2_nn (sub_nonneg.mpr ht))
    (fun _ _ ht _ => sB3_nn (sub_nonneg.mpr ht))
    (fun _ _ ht _ => sB4_nn (sub_nonneg.mpr ht))
    (fun _ ht _ => sT_nn (by linarith)) a b ha hab le_rfl
  linarith

end PrimeGaps.Envelope

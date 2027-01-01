module

public import Excision.Histories
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-! Strictly increasing changes between advanced and slice time. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {F H : ℝ → ℝ} {g k : ℝ}

theorem trend_continuous (q : Trend g H) : Continuous H := by
  rw [Metric.continuous_iff]
  intro b ε e
  have hk : 0 < 1+g := by linarith [q.nonneg]
  refine ⟨ε/(1+g),div_pos e hk,?_⟩
  intro a h
  rw [Real.dist_eq] at h ⊢
  have d := (lt_div_iff₀ hk).mp h
  rcases le_total b a with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at d
    rw [abs_of_nonneg (sub_nonneg.mpr (q.mono l))]
    linarith [q.rise b a l]
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at d
    rw [abs_of_nonpos (sub_nonpos.mpr (q.mono l))]
    linarith [q.rise a b l]

structure Clock (F : ℝ → ℝ) : Prop where
  continuous : Continuous F
  expands : ∃ k : ℝ, 0 < k ∧ ∀ x y, x ≤ y → k*(y-x) ≤ F y-F x

theorem clock_strict (c : Clock F) : StrictMono F := by
  obtain ⟨k,hk,e⟩ := c.expands
  intro x y h
  exact sub_pos.mp ((mul_pos hk (sub_pos.mpr h)).trans_le (e x y h.le))

theorem clock_onto (c : Clock F) : Function.Surjective F := by
  obtain ⟨k,hk,e⟩ := c.expands
  intro t
  let a := (|t-F 0|+1)/k
  have hp : 0 < a := by unfold a; positivity
  have ha : k*a = |t-F 0|+1 := mul_div_cancel₀ _ hk.ne'
  have l := e (-a) 0 (by linarith)
  have r := e 0 a hp.le
  have lo : F (-a) ≤ t := by linarith [neg_le_abs (t-F 0)]
  have hi : t ≤ F a := by linarith [le_abs_self (t-F 0)]
  obtain ⟨x,_,z⟩ := intermediate_value_Icc (show -a ≤ a by linarith)
    c.continuous.continuousOn (show t ∈ Set.Icc (F (-a)) (F a) from ⟨lo,hi⟩)
  exact ⟨x,z⟩

def undo (c : Clock F) := Function.surjInv (clock_onto c)

theorem clock_back (c : Clock F) (x : ℝ) : F (undo c x) = x :=
  Function.rightInverse_surjInv (clock_onto c) x

theorem back_clock (c : Clock F) (x : ℝ) : undo c (F x) = x :=
  (clock_strict c).injective (clock_back c _)

theorem undo_mono (c : Clock F) : Monotone (undo c) := by
  intro a b h
  by_contra! bad
  have l := clock_strict c bad
  rw [clock_back c b,clock_back c a] at l
  exact h.not_gt l

def advanced (H : ℝ → ℝ) (t : ℝ) := t + H t
def slice (F : ℝ → ℝ) (v : ℝ) := v - F v

theorem advanced_clock (q : Trend g H) : Clock (advanced H) := by
  refine ⟨continuous_id.add (trend_continuous q),1,by norm_num,?_⟩
  intro a b h
  unfold advanced
  linarith [q.mono h]

theorem slice_clock (q : Trend k F) (hk : k < 1) : Clock (slice F) := by
  refine ⟨continuous_id.sub (trend_continuous q),1-k,by linarith,?_⟩
  intro a b h
  unfold slice
  linarith [q.rise _ _ h]

end Excision

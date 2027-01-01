module

public import Thermal.Levels
public import Thermal.Tensor
public import Mathlib.Analysis.Complex.Basic

/-! Main result expressed directly on coherence entries of the generators. -/

@[expose] public section

noncomputable section
namespace Thermal
open Op

variable {α : Type*} [Fintype α] [DecidableEq α]

def coherenceError (d p : α → ℝ) (s : ℝ) (i j : α) : ℝ :=
  ‖tensor (diagonal p) (unitOp i j) i j - groupedZero s d (unitOp i j) i j‖

theorem coherence_value (d p : α → ℝ) (s : ℝ) (i j : α) (hij : i ≠ j) :
    coherenceError d p s i j = |p i + p j - grouped s (d i) (d j)| / 2 := by
  have h : tensor (diagonal p) (unitOp i j) i j - groupedZero s d (unitOp i j) i j =
      -((p i + p j - grouped s (d i) (d j) : ℝ) : ℂ)/2 := by
    rw [grouped_decay]
    simp [tensor,row,diagonal,unitOp,hij]
    ring
  rw [coherenceError,h,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]

def CoherenceFit (d p : α → ℝ) (s ε : ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i j, i ≠ j → coherenceError d p s i j ≤ ε

theorem generator_bound_iff (d p : α → ℝ) (s ε : ℝ) :
    CoherenceFit d p s ε ↔ Star.PairFit d p s (2*ε) := by
  unfold CoherenceFit Star.PairFit
  apply and_congr_right
  intro _
  constructor <;> intro h i j hij <;> have hv := h i j hij
  · rw [coherence_value _ _ _ _ _ hij] at hv
    unfold Star.within
    linarith
  · rw [coherence_value _ _ _ _ _ hij]
    unfold Star.within at hv
    linarith

namespace Star

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : Frame}

/-- The best worst coherence error for a real diagonal shared jump.
The strength s is the physical zero-frequency power, not its square root. -/
theorem generator_minimax (z : Interior ι f) (offset s ε : ℝ) (hs : 0 < s) :
    (∃ p, CoherenceFit (levels z offset) p s ε) ↔ s*f.optimum/2 ≤ ε := by
  simp only [generator_bound_iff,physical_minimax z offset s _ hs]
  constructor <;> intro h <;> linarith

theorem optimal_generator (z : Interior ι f) (offset s : ℝ) (hs : 0 < s) :
    CoherenceFit (levels z offset) (fun i => s*values (optimalRates z) i) s
      (s*f.optimum/2) := by
  rw [generator_bound_iff,rescale _ _ _ _ hs,unscaled_iff]
  rw [show 2*(s*f.optimum/2)/s = f.optimum by field_simp]
  exact attains z

theorem generator_zero_iff (z : Interior ι f) (offset s : ℝ) (hs : 0 < s) :
    (∃ p, CoherenceFit (levels z offset) p s 0) ↔ f.b = 0 ∨ f.a=f.L := by
  rw [generator_minimax _ _ _ _ hs,← f.optimum_zero_iff]
  constructor
  · intro h
    have hm : s*f.optimum ≤ 0 := by linarith
    apply le_antisymm _ f.optimum_nonneg
    by_contra! h
    exact (not_lt.mpr hm) (mul_pos hs h)
  · intro h
    rw [h,mul_zero,zero_div]

end Star
end Thermal

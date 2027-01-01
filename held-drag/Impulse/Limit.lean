module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FunProp
public import Impulse.Basic

/-! Moving a strictly feasible point off the unit circle. -/

@[expose] public section

noncomputable section
namespace Impulse

open Filter Topology

theorem perturb {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousAt f a) (h : 0 < f a) :
    ∃ v, a < v ∧ 0 < f v := by
  have hp : ∀ᶠ v in 𝓝 a, 0 < f v := continuousAt_const.eventually_lt hc h
  have hh : ∀ᶠ v in 𝓝[>] a, a < v := self_mem_nhdsWithin
  exact (hh.and (hp.filter_mono nhdsWithin_le_nhds)).exists

theorem divergence {R c : ℝ} (hr : 1 < R) (hc : 0 < c) (L : ℝ) :
    ∃ k : ℕ, L < c*R^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/c) hr
  exact ⟨k,(div_lt_iff₀' hc).mp hk⟩

end Impulse

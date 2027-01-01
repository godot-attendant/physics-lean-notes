module

public import Probe.Flags

/-! Exact classical matching strategies in all exceptional regimes. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem zero_match (u : curvature a d g = 0) (p : Split x y) (b c : ℝ) :
    Flags a b c d g x y (assist a b c d g x y) := by
  have l := p.left
  have r := p.right
  have h : assist a b c d g x y=(|a|+|b|)*x+(|d|+|c|)*y := by
    rw [assist,curve,root,u]
    simp only [mul_zero,zero_mul,add_zero,Real.sqrt_sq (show 0 ≤ |a| *x+|d| *y by positivity)]
    ring
  rw [h]
  exact basis_flags p _ _ _ _ _

theorem quiet_match (p : Split x y) (a d g : ℝ) :
    Flags a 0 0 d g x y (assist a 0 0 d g x y) := by
  have k : assist a 0 0 d g x y=solo a 0 0 d g x y := by
    rw [assist_corner p,solo_branches p]
    simp [corner,rad,contrast]
  rw [k]
  exact Flags.leaf p

theorem classical_match (p : Split x y)
    (e : ¬ (0 < x ∧ 0 < y ∧ 0 < curvature a d g ∧ (b ≠ 0 ∨ c ≠ 0))) :
    Flags a b c d g x y (assist a b c d g x y) := by
  rcases p.left.eq_or_lt with u|u
  · subst x
    have k : y = 1 := by linarith only [p.total]
    subst y
    rw [assist,mono_R (abs_nonneg _),← solo_right a b c d g]
    exact Flags.leaf pureR
  rcases p.right.eq_or_lt with w|w
  · subst y
    have k : x = 1 := by linarith only [p.total]
    subst x
    rw [assist,mono_L (abs_nonneg _),← solo_left a b c d g]
    exact Flags.leaf pureL
  rcases (curvature_pos a d g).eq_or_lt with j|j
  · exact zero_match j.symm p _ _
  have m : ¬ (b ≠ 0 ∨ c ≠ 0) := fun f => e ⟨u,w,j,f⟩
  simp only [not_or,not_not] at m
  rw [m.1,m.2]
  exact quiet_match p a d g

end Probe

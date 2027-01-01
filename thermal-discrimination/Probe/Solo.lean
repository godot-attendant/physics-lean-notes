module

public import Probe.Bridge

/-! Ancilla-free probes and the strict interior gap for a nonzero population-transfer block. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def contrast (a b c d g x y : ℝ) :=
  Real.sqrt ((a*x-d*y+(c*y-b*x))^2+4*g^2*x*y)

theorem solo_branches (f : Split x y) (a b c d g : ℝ) :
    solo a b c d g x y = max |(a+b)*x+(c+d)*y| (contrast a b c d g x y) := by
  unfold solo corner rad contrast
  rw [mul_one,mul_one,mul_pow,Real.sq_sqrt f.mul,mul_one,mul_one]
  congr 2 <;> ring_nf

theorem control_trace (e : Split x y) (a b c d : ℝ) :
    |(a+b)*x+(c+d)*y| ≤ max (|a|+|b|) (|d|+|c|) := by
  have k : |a+b| ≤ max (|a|+|b|) (|d|+|c|) := (abs_add_le _ _).trans (le_max_left _ _)
  have v : |c+d| ≤ max (|a|+|b|) (|d|+|c|) := by
    rw [add_comm c d]
    exact (abs_add_le _ _).trans (le_max_right _ _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg e.left,abs_of_nonneg e.right]
  exact (add_le_add (mul_le_mul_of_nonneg_right k e.left)
    (mul_le_mul_of_nonneg_right v e.right)).trans_eq (by rw [← mul_add,e.total,mul_one])

theorem control_shift (e : Split x y) (b c : ℝ) : |c*y-b*x| ≤ |b| *x+|c| *y := by
  refine (abs_sub _ _).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_nonneg e.left,abs_of_nonneg e.right,add_comm]

theorem contrast_strict (f : Split x y) (p : 0 < x) (q : 0 < y) (w : g ≠ 0)
    (j : b ≠ 0 ∨ c ≠ 0) (a d : ℝ) :
    contrast a b c d g x y < |b| *x+|c| *y+rad a d g x y := by
  have l : 0 < |b| *x+|c| *y := by
    rcases j with h|h <;> positivity
  have h : |a*x-d*y| < rad a d g x y := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (rad_pos _ _ _ _ _),sq_abs,rad_sq f]
    exact lt_add_of_pos_right _ (by positivity)
  have t := control_shift f b c
  have k : (a*x-d*y)*(c*y-b*x) < rad a d g x y*(|b| *x+|c| *y) := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left t (abs_nonneg _))
      (mul_lt_mul_of_pos_right h l)
  have u := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at u
  unfold contrast
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) (add_nonneg l.le (rad_pos _ _ _ _ _)),
    Real.sq_sqrt (by positivity)]
  linarith only [u,k,rad_sq f a d g]

end Probe

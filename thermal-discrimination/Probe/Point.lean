module

public import Probe.Frame

/-! A polynomial lower bound on the pointwise coherent advantage. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem half_difference (u : 0 ≤ a) (v : a ≤ 1) (w : 0 ≤ b) (k : 0 ≤ t)
    (p : 2*t ≤ a^2-b^2) : t ≤ a-b := by
  have s : b ≤ a := (sq_le_sq₀ w u).mp (by linarith only [p,k])
  nlinarith only [p,mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 2-(a+b) by linarith only [s,v])]

theorem diff_abs (f : Split x y) (a d : ℝ) :
    |a*x-d*y| ≤ |a| *x+|d| *y ∧ |a*x+d*y| ≤ |a| *x+|d| *y := by
  simpa only [abs_mul,abs_of_nonneg f.left,abs_of_nonneg f.right] using
    And.intro (abs_sub (a*x) (d*y)) (abs_add_le (a*x) (d*y))

theorem arc_gap (h : Frame a b c d g) (f : Split x y)
    (j : |l| ≤ |a| *x+|d| *y) :
    2*curvature a d g*(x*y) ≤ arc a d g x y-|l| := by
  have p := curvature_pos a d g
  apply half_difference (arc_pos _ _ _ _ _) (h.bounds f).2 (abs_nonneg _)
    (mul_nonneg (by positivity) f.mul)
  rw [arc_square f]
  linarith only [pow_le_pow_left₀ (abs_nonneg _) j 2]

theorem arc_exact (f : Split x y) (u : 0 < curvature a d g) :
    (arc a d g x y)^2 = (a*x-d*y)^2+4*g^2*x*y := by
  have k : a*d ≤ g^2 := by
    rw [curvature,lt_max_iff,or_iff_right (lt_irrefl _)] at u
    exact (le_max_left _ _).trans (sub_pos.mp u).le
  rw [arc,high_root f k,rad_sq f]

theorem contrast_gap (h : Frame a b c d g) (f : Split x y) (u : 0 < curvature a d g) :
    2*curvature a d g*transfer b c x y*(x*y) ≤
      assist a b c d g x y - contrast a b c d g x y := by
  have k := f.transfer_nonneg b c
  have t : |c*y-b*x| ≤ transfer b c x y := control_shift f b c
  have j := arc_gap h f (diff_abs f a d).1
  have l : (a*x-d*y)*(c*y-b*x) ≤ |a*x-d*y| *transfer b c x y := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
  apply half_difference (add_nonneg k (arc_pos _ _ _ _ _)) (h.top _ _ f)
    (Real.sqrt_nonneg _) (mul_nonneg (by positivity) f.mul)
  change _ ≤ (transfer b c x y+arc a d g x y)^2 - _
  have p := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at p
  have xx := f.left
  have yy := f.right
  rw [Real.sq_sqrt (by positivity)]
  linarith only [p,l,mul_le_mul_of_nonneg_right j k,arc_exact f u]

theorem trace_gap (h : Frame a b c d g) (f : Split x y) :
    2*curvature a d g*transfer b c x y*(x*y) ≤
      assist a b c d g x y - |(a+b)*x+(c+d)*y| := by
  have k : |(a+b)*x+(c+d)*y| ≤ |a*x+d*y|+transfer b c x y := by
    rw [show (a+b)*x+(c+d)*y=a*x+d*y+(b*x+c*y) by ring]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    simpa only [transfer,abs_mul,abs_of_nonneg f.left,abs_of_nonneg f.right] using abs_add_le (b*x) (c*y)
  have t := arc_gap h f (diff_abs f a d).2
  have w := mul_le_of_le_one_right
    (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (curvature_pos a d g)) f.mul) (h.bounds f).1
  change _ ≤ transfer b c x y+arc a d g x y-_
  linarith only [w,k,t]

theorem point_gap (h : Frame a b c d g) (f : Split x y) (u : 0 < curvature a d g) :
    2*curvature a d g*(|b|+|c|)*(x*y)^2 ≤
      assist a b c d g x y - solo a b c d g x y := by
  rw [solo_branches f]
  have w := mul_le_mul_of_nonneg_left (f.transfer_bound b c)
    (mul_nonneg (show 0 ≤ 2*curvature a d g by positivity) f.mul)
  rcases le_total |(a+b)*x+(c+d)*y| (contrast a b c d g x y) with k|k
  · rw [max_eq_right k]
    linarith only [contrast_gap h f u,w]
  · rw [max_eq_left k]
    linarith only [trace_gap h f,w]

end Probe

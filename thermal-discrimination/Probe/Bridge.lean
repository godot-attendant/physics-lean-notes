module

public import Probe.Basic

/-! Merging the two possible trace-norm branches, including the semidefinite case. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem curvature_pos (a d g : ℝ) : 0 ≤ curvature a d g := le_max_left _ _

theorem high_root (e : Split x y) (p : a*d ≤ g^2) :
    root |a| |d| (curvature a d g) x y = rad a d g x y := by
  apply (sq_eq_sq₀ (root_pos _ _ _ _ _) (rad_pos _ _ _ _ _)).mp
  rw [root_sq e (curvature_pos _ _ _),rad_sq e,curvature,
    max_eq_right (sub_nonneg.mpr (max_le p (sq_nonneg g)))]
  linear_combination x^2*sq_abs a + y^2*sq_abs d + (2*x*y)*abs_product a d

theorem low_root (e : Split x y) (p : g^2 ≤ a*d) :
    root |a| |d| (curvature a d g) x y = |a*x+d*y| := by
  have k := (sq_nonneg g).trans p
  apply (sq_eq_sq₀ (root_pos _ _ _ _ _) (abs_nonneg _)).mp
  rw [root_sq e (curvature_pos _ _ _),sq_abs,curvature,max_eq_left k,
    max_eq_left (sub_nonpos.mpr p)]
  have v : |a| *|d| = a*d := by rw [← abs_mul,abs_of_nonneg k]
  linear_combination x^2*sq_abs a + y^2*sq_abs d + (2*x*y)*v

theorem root_identity (e : Split x y) (a d g : ℝ) :
    root |a| |d| (curvature a d g) x y = corner a d g x y := by
  have h := abs_nonneg (a*x+d*y)
  have v := rad_pos a d g x y
  rcases le_total (a*d) (g^2) with p|p
  · rw [high_root e p,corner,max_eq_right]
    rw [← sq_le_sq₀ h v,sq_abs,rad_sq e]
    linarith only [mul_le_mul_of_nonneg_right p e.mul]
  · rw [low_root e p,corner,max_eq_left]
    rw [← sq_le_sq₀ v h,sq_abs,rad_sq e]
    linarith only [mul_le_mul_of_nonneg_right p e.mul]

theorem assist_corner (e : Split x y) (a b c d g : ℝ) :
    assist a b c d g x y = |b| *x+|c| *y+corner a d g x y := by
  rw [assist,curve,root_identity e]

theorem corner_sq (e : Split x y) (a d g : ℝ) :
    (corner a d g x y)^2 = max ((a*x+d*y)^2) ((a*x-d*y)^2+4*g^2*x*y) := by
  have u := abs_nonneg (a*x+d*y)
  have v := rad_pos a d g x y
  unfold corner
  rcases le_total |a*x+d*y| (rad a d g x y) with p|p
  · have h := pow_le_pow_left₀ u p 2
    rw [sq_abs,rad_sq e] at h
    rw [max_eq_right p,rad_sq e,max_eq_right h]
  · have h := pow_le_pow_left₀ v p 2
    rw [sq_abs,rad_sq e] at h
    rw [max_eq_left p,sq_abs,max_eq_left h]

end Probe

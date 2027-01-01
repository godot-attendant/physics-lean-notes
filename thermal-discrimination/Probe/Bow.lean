module

public import Probe.Frame

/-! A uniform affine upper support with a variance penalty. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def cross (A D U x y t s : ℝ) :=
  (A*x+D*y)*(A*t+D*s)+2*U*(x*s+y*t)

theorem cross_disc (p : Split x y) (q : Split t s) (f : 0 ≤ U) (A D : ℝ) :
    (cross A D U x y t s)^2 - (root A D U x y * root A D U t s)^2 =
      4*U*(A*D+U)*(x-t)^2 := by
  have h : x*s-y*t=x-t := by linear_combination x*q.total-t*p.total
  rw [mul_pow,root_sq p f,root_sq q f,← h]
  unfold cross
  ring

theorem cross_bounds (p : Split x y) (q : Split t s) (a : 0 ≤ A) (d : 0 ≤ D)
    (u : 0 ≤ U) (z : A ≤ 1) (w : D ≤ 1) (v : U ≤ 1) :
    0 ≤ cross A D U x y t s ∧ cross A D U x y t s ≤ 3 := by
  have c {x y A D : ℝ} (p : Split x y) (a : 0 ≤ A) (d : 0 ≤ D) (z : A ≤ 1) (w : D ≤ 1) :
      0 ≤ A*x+D*y ∧ A*x+D*y ≤ 1 :=
    ⟨add_nonneg (mul_nonneg a p.left) (mul_nonneg d p.right),
      (add_le_add (mul_le_of_le_one_left p.left z) (mul_le_of_le_one_left p.right w)).trans_eq p.total⟩
  have h := c p a d z w
  have k := c q a d z w
  have m := c q.swap p.left p.right p.xle p.yle
  have n := (mul_le_of_le_one_right h.1 k.2).trans h.2
  have j := (mul_le_of_le_one_right u m.2).trans v
  exact ⟨add_nonneg (mul_nonneg h.1 k.1) (mul_nonneg (by positivity) m.1),
    by unfold cross;linarith only [n,j]⟩

theorem difference_four (u : 0 ≤ a) (v : a ≤ 3) (w : 0 ≤ b) (k : b ≤ 1)
    (p : 0 ≤ t) (j : 4*t ≤ a^2-b^2) : t ≤ a-b := by
  have s : b ≤ a := (sq_le_sq₀ w u).mp (by linarith only [p,j])
  nlinarith only [j,mul_nonneg (sub_nonneg.mpr s) (show 0 ≤ 4-(a+b) by linarith only [k,v])]

theorem cross_error (h : Frame a b c d g) (p : Split x y) (q : Split t s) :
    (curvature a d g)^2*(x-t)^2 ≤
    cross |a| |d| (curvature a d g) x y t s - arc a d g x y*arc a d g t s := by
  have v := curvature_pos a d g
  have m := cross_bounds p q (abs_nonneg _) (abs_nonneg _) v h.left h.right h.amp
  apply difference_four m.1 m.2 (mul_nonneg (arc_pos _ _ _ _ _) (arc_pos _ _ _ _ _))
    ((mul_le_of_le_one_right (arc_pos _ _ _ _ _) (h.bounds q).2).trans (h.bounds p).2)
    (by positivity)
  unfold arc
  rw [cross_disc p q v]
  linarith only [show 0 ≤ |a| *|d| *curvature a d g*(x-t)^2 by positivity]

theorem split_loss (p : Split x y) (q : Split t s) :
    (x*y)^2 ≤ 2*((x-t)^2+(t*s)^2) := by
  have w : x*y-t*s=(x-t)*(y-t) := by linear_combination t*p.total-t*q.total
  have u : (y-t)^2 ≤ 1 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1-(y-t) by linarith only [p.yle,q.left])
      (show 0 ≤ 1+(y-t) by linarith only [q.xle,p.right])]
  have v := mul_le_of_le_one_right (sq_nonneg (x-t)) u
  rw [← mul_pow,← w] at v
  linarith only [v,sq_nonneg (x*y-2*(t*s))]

end Probe

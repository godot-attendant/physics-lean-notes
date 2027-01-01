module

public import Probe.Bow
public import Probe.Point
public import Probe.Flags

/-! A single affine certificate for every finite classical record at a given mean. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def bonus (a b c d g : ℝ) :=
  min ((curvature a d g)^2) (2*curvature a d g*(|b|+|c|))

def rebate (a b c d g x y : ℝ) := bonus a b c d g*(x*y)^2/2

def flagLine (a b c d g x y t s : ℝ) :=
  arc a d g x y*transfer b c t s + cross |a| |d| (curvature a d g) x y t s

theorem bonus_nonneg (a b c d g : ℝ) : 0 ≤ bonus a b c d g := by
  have k := curvature_pos a d g
  unfold bonus
  positivity

theorem bonus_pos (u : 0 < curvature a d g) (v : b ≠ 0 ∨ c ≠ 0)
    (p : 0 < x) (q : 0 < y) : 0 < rebate a b c d g x y := by
  unfold rebate bonus
  rcases v with j|j <;> positivity

theorem reserve (p : Split x y) (q : Split t s) (k : 0 ≤ m) (v : m ≤ 1)
    (a b c d g : ℝ) :
    m*rebate a b c d g x y ≤ (curvature a d g)^2*(x-t)^2 +
      m*(2*curvature a d g*(|b|+|c|)*(t*s)^2) := by
  have n := bonus_nonneg a b c d g
  have u : m*bonus a b c d g ≤ (curvature a d g)^2 :=
    (mul_le_of_le_one_left n v).trans (min_le_left _ _)
  have w : bonus a b c d g ≤ 2*curvature a d g*(|b|+|c|) := min_le_right _ _
  unfold rebate
  linarith only [mul_le_mul_of_nonneg_left (split_loss p q) (mul_nonneg k n),
    mul_le_mul_of_nonneg_right u (sq_nonneg (x-t)),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (sq_nonneg (t*s))) k]

theorem leaf_line (h : Frame a b c d g) (u : 0 < curvature a d g)
    (p : Split x y) (q : Split t s) :
    arc a d g x y*(solo a b c d g t s+rebate a b c d g x y) ≤ flagLine a b c d g x y t s := by
  have k := arc_pos a d g x y
  have v := reserve p q k (h.bounds p).2 a b c d g
  have w : 2*curvature a d g*(|b|+|c|)*(t*s)^2 ≤
      transfer b c t s+arc a d g t s-solo a b c d g t s := point_gap h q u
  unfold flagLine
  linarith only [v,cross_error h p q,mul_le_mul_of_nonneg_left w k]

theorem flag_linear (a b c d g x y t s : ℝ) :
    flagLine a b c d g x y t s =
    flagLine a b c d g x y 1 0*t+flagLine a b c d g x y 0 1*s := by
  unfold flagLine transfer cross
  ring

theorem flag_contact (p : Split x y) (a b c d g : ℝ) :
    flagLine a b c d g x y x y = arc a d g x y*assist a b c d g x y := by
  change arc a d g x y*transfer b c x y+cross |a| |d| (curvature a d g) x y x y =
    arc a d g x y*(transfer b c x y+arc a d g x y)
  unfold cross
  linear_combination -arc_square p a d g

theorem flag_gap (h : Frame a b c d g) (u : 0 < curvature a d g)
    (p : Split x y) (i : 0 < x) (j : 0 < y) (e : Flags a b c d g x y l) :
    l+rebate a b c d g x y ≤ assist a b c d g x y := by
  apply le_of_mul_le_mul_left _ (arc_live u i j)
  rw [← flag_contact p,flag_linear]
  exact e.linear fun t s q => (leaf_line h u p q).trans_eq (flag_linear _ _ _ _ _ _ _ _ _)

end Probe

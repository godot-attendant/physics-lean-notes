module

public import Probe.Advantage

/-! Eliminate the endpoint branches for population changes on the same ray. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

theorem closed_penalty (h : |a|+|b| ≤ |d|+|c|) :
    penalty a b c d = |d| *(|d|+|c| -(|a|+|b|))/2 := by
  rw [penalty,max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h),
    mul_zero,zero_add]

theorem tied_cost (e : |a|+|b| = |d|+|c|) (k : 0 ≤ a*d) : loss a b c d = a*d := by
  rw [loss,closed_penalty e.le,e,sub_self,mul_zero,zero_div,add_zero,max_eq_left k]

theorem before_jump (w : a+b=c+d) (e : c ≤ b) (f : b ≤ 0) :
    loss a b c d = max (a*d) ((max 0 d)^2) := by
  have v := e.trans f
  have h : a ≤ d := by linarith only [w,e]
  rcases le_total d 0 with k|k
  · have j := h.trans k
    have l := mul_nonneg_of_nonpos_of_nonpos j k
    rw [max_eq_left k,zero_pow (by decide : (2:ℕ) ≠ 0),max_eq_left l,tied_cost _ l]
    rw [abs_of_nonpos j,abs_of_nonpos k,abs_of_nonpos v,abs_of_nonpos f]
    linarith only [w]
  have u : a*d ≤ d^2 := by rw [sq];exact mul_le_mul_of_nonneg_right h k
  rw [max_eq_right k,max_eq_right u,loss]
  rcases le_total a 0 with j|j
  · have t := mul_nonpos_of_nonpos_of_nonneg j k
    have z : |a|+|b| ≤ |d|+|c| := by
      rw [abs_of_nonpos j,abs_of_nonpos f,abs_of_nonpos v,abs_of_nonneg k]
      linarith only [w,k]
    rw [max_eq_right t,closed_penalty z,abs_of_nonpos j,abs_of_nonpos f,
      abs_of_nonpos v,abs_of_nonneg k]
    linear_combination d/2*w
  · have t := mul_nonneg j k
    have z : |a|+|b| ≤ |d|+|c| := by
      rw [abs_of_nonneg j,abs_of_nonpos f,abs_of_nonpos v,abs_of_nonneg k]
      linarith only [w,e]
    rw [max_eq_left t,closed_penalty z,abs_of_nonneg j,abs_of_nonpos f,
      abs_of_nonpos v,abs_of_nonneg k]
    linear_combination d/2*w

theorem after_jump (w : a+b=c+d) (e : b ≤ c) (f : 0 ≤ b) (k : 0 ≤ d) :
    loss a b c d = max (a*d) ((max 0 d)^2) := by
  have j : d ≤ a := by linarith only [w,e]
  have y := k.trans j
  have t : d^2 ≤ a*d := by rw [sq];exact mul_le_mul_of_nonneg_right j k
  rw [max_eq_right k,max_eq_left t,tied_cost _ (mul_nonneg y k)]
  rw [abs_of_nonneg y,abs_of_nonneg f,abs_of_nonneg (f.trans e),abs_of_nonneg k]
  linarith only [w]

end Probe

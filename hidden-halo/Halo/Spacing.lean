module

public import Halo.Basic

/-! Exact spacing transition and a fixed adversarial density ratio for each tolerance. -/

@[expose] public section

noncomputable section
namespace Halo

variable {L a b x y z u v M Q w t d : ℝ} {f h g W : ℝ → ℝ}

def Tolerance (t : ℝ) := 0 < t ∧ t < 1
def adversary (t : ℝ) := ((1+t)*(2-t))/((1-t)*(2+t))
def cutoff (t : ℝ) := ((1-t)^2*(2+t)/((1+t)^2*(2-t)))^2
def slopeTerm (t k : ℝ) := (2+t)*k-2*(1+t)
def slack (t k y : ℝ) := (2-t)-2*(1-t)*k+y*k^3*slopeTerm t k

theorem Tolerance.den (h : Tolerance t) : 0 < 1-t := sub_pos.mpr h.2

theorem Tolerance.plus (h : Tolerance t) : 0 < 2+t := by linarith only [h.1]

theorem Tolerance.minus (h : Tolerance t) : 0 < 2-t := by linarith only [h.2]

theorem adversary_gt (h : Tolerance t) : 1 < adversary t := by
  rw [adversary,lt_div_iff₀ (mul_pos h.den h.plus)]
  linarith only [h.1]

theorem adversary_product (h : Tolerance t) :
    cutoff t*(adversary t)^3 = ((1-t)*(2-t))/((1+t)*(2+t)) := by
  have a := h.den
  have b := h.plus
  have c := h.minus
  have d := h.1
  unfold cutoff adversary
  field_simp

theorem slope_adversary (h : Tolerance t) : 0 < slopeTerm t (adversary t) := by
  have a := h.den
  have b := h.plus
  have d := h.1
  unfold slopeTerm adversary
  field_simp
  nlinarith

theorem critical_identity (h : Tolerance t) (x : ℝ) :
    slack t (x*adversary t) (cutoff t) =
      (2-t)/(2+t)*(x-1)^2*((2-t)*x^2+2*x+(2+t)) := by
  rw [slack,mul_pow x (adversary t),mul_left_comm (cutoff t) (x^3),adversary_product h]
  have a := h.den
  have b := h.plus
  have d := h.1
  unfold slopeTerm adversary
  field_simp
  ring

theorem critical_zero (h : Tolerance t) : slack t (adversary t) (cutoff t) = 0 := by
  simpa using critical_identity h 1

theorem critical_nonneg (h : Tolerance t) (z : 1 ≤ x) : 0 ≤ slack t x (cutoff t) := by
  have k := zero_lt_one.trans (adversary_gt h)
  have m := zero_lt_one.trans_le z
  have e := critical_identity h (x/adversary t)
  rw [div_mul_cancel₀ _ k.ne'] at e
  rw [e]
  have a := h.minus
  have b := h.plus
  positivity

theorem sufficient_slack (h : Tolerance t) (z : 1 ≤ x)
    (n : cutoff t ≤ y) (k : y*x^3 ≤ 1) : 0 ≤ slack t x y := by
  rcases le_total 0 (slopeTerm t x) with r|r
  · have v := mul_le_mul_of_nonneg_right n
      (mul_nonneg (pow_nonneg (zero_le_one.trans z) 3) r)
    have g := critical_nonneg h z
    unfold slack at g ⊢
    linarith only [v,g]
  · have v := mul_le_mul_of_nonpos_right k r
    simp only [slack,slopeTerm] at v ⊢
    linarith only [v,mul_nonneg h.1.le (sub_nonneg.mpr z)]

theorem adversary_compatible (h : Tolerance t) (r : u^3 < cutoff t) :
    adversary t*u ≤ 1 := by
  have a := zero_lt_one.trans (adversary_gt h)
  have k := mul_lt_mul_of_pos_right r (pow_pos a 3)
  rw [adversary_product h,mul_comm,← mul_pow] at k
  have b : (1-t)*(2-t)/((1+t)*(2+t)) < 1 := by
    rw [div_lt_iff₀ (mul_pos (by linarith only [h.1]) h.plus)]
    linarith only [h.1]
  by_contra! v
  exact (k.trans b).not_ge (one_le_pow₀ v.le)

theorem adversary_fails (h : Tolerance t) (r : y < cutoff t) :
    slack t (adversary t) y < 0 := by
  have a := zero_lt_one.trans (adversary_gt h)
  have v := mul_lt_mul_of_pos_right r (mul_pos (pow_pos a 3) (slope_adversary h))
  have g := critical_zero h
  unfold slack at g ⊢
  linarith only [v,g]

end Halo

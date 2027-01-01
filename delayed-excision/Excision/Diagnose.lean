module

public import Excision.Threshold

/-! A rounded endpoint test, independent of the chosen growth ceiling. -/

@[expose] public section

noncomputable section
namespace Excision

variable {p : Limits} {R E T d t r s W y : ℝ} {n : ℕ}

variable {k g x a b z : ℝ} {h : ℝ → ℝ} {forward : Prop}


theorem growth_ratio (a : 0 < k) (r : 0 < R) (e : 0 < E) (u : 0 < x)
    (h : Track k g E R E y x T) (hy : 0 < y) :
    1 - (x/y)/(E/R) ≤ k*T := by
  have b := reduce_track a h
  rw [mul_div_cancel₀ _ e.ne'] at b
  have z := (passage_estimates b).2
  have p := mul_pos e (div_pos hy u)
  have d := Real.log_le_sub_one_of_pos (div_pos r p)
  rw [Real.log_div r.ne' p.ne'] at d
  rw [show (x/y)/(E/R) = R/(E*(y/x)) by field_simp]
  linarith only [d,z]

theorem endpoint_rejection (r : 0 < R) (hy : 0 < y) (u : 0 < x)
    (base : 2.4 ≤ E) (start : 0.95 ≤ E/R) (finish : x/y ≤ 0.72) (length : T ≤ 200)
    (h : Track (0.283*0.01/E) g E R E y x T) : False := by
  have e : 0 < E := by linarith
  have a : 0 < 0.283*0.01/E := by positivity
  have l := growth_ratio a r e u h hy
  have b : (x/y)/(E/R) ≤ 0.72/0.95 := by
    rw [div_le_div_iff₀ (div_pos e r) (by norm_num : (0:ℝ) < 0.95)]
    linarith
  have c : (0.283*0.01/E)*T ≤ (0.283*0.01/2.4)*200 := by
    apply (mul_le_mul_of_nonneg_left length a.le).trans
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) base) (by norm_num)
  linarith only [b,c,l]

end Excision

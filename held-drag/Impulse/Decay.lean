module

public import Impulse.Contrast

/-! A strict margin implies contraction over pairs of exchanges. -/

@[expose] public section

noncomputable section
namespace Impulse.Contrast

variable {m : ℕ} {n r a b w : ℝ}

theorem sum_norm (x y : V m) :
    Q (x+y) ≤ 2*Q x + 2*Q y := by
  have h := norm_nonneg (x-y)
  rw [norm_sub] at h
  rw [norm_add]
  linarith only [h]

theorem observe {x y d : V m} (h : Band a b (sample r x y) d) :
    Q x ≤ 4*(b^2+a^2)*Q d + 2*r^2*Q y := by
  have h1 := sum_norm (sample r x y - a • d) (a • d)
  rw [sub_add_cancel, norm_scale] at h1
  have h2 := sum_norm (sample r x y) ((-r) • y)
  have he : sample r x y + (-r) • y = x := by simp [sample]
  rw [he, norm_scale] at h2
  unfold Band at h
  linarith only [h,h1,h2]

def ratio (n r a w : ℝ) := (a-r) + (n*(w-r))^2
def factor (n r a b w : ℝ) :=
  ratio n r a w * (4*(b^2+a^2)+2*r^2) + 1 + n*diag r a w

theorem ratio_pos (h : Center n r a w) : 0 < ratio n r a w :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr h.ha) (sq_nonneg _)

theorem factor_pos (h : Center n r a w) (b : ℝ) : 0 < factor n r a b w := by
  unfold factor
  have h1 := ratio_pos h
  have h2 := diag_pos h
  have h3 := h.hn
  positivity

theorem estimate (h : Center n r a w) {x y d : V m}
    (hb : Band a b (sample r x y) d) :
    storage n r a w x y ≤ factor n r a b w * (Q d+Q y) := by
  have hq := norm_nonneg ((n*(w-r)) • x-y)
  rw [norm_sub, norm_scale, dot_scaleL] at hq
  have h1 := mul_le_mul_of_nonneg_left (observe hb) (ratio_pos h).le
  have h2 : 0 ≤ (ratio n r a w * (2*r^2) + 1 + n*diag r a w)*Q d :=
    mul_nonneg (by
      have h3 := h.hn
      have h4 := diag_pos h
      have h5 := ratio_pos h
      positivity) (norm_nonneg _)
  have h3 : 0 ≤ ratio n r a w*(4*(b^2+a^2))*Q y :=
    mul_nonneg (mul_nonneg (ratio_pos h).le (by positivity)) (norm_nonneg _)
  unfold storage factor
  unfold ratio at *
  linarith only [hq,h1,h2,h3]

def rate (n r a b w : ℝ) :=
  factor n r a b w / (factor n r a b w + n*(radiusSq n r a w-b^2))

theorem rate_interval (h : Center n r a w) (hg : b^2 < radiusSq n r a w) :
    0 < rate n r a b w ∧ rate n r a b w < 1 := by
  have f := factor_pos h b
  have p := mul_pos h.hn (sub_pos.mpr hg)
  exact ⟨div_pos f (add_pos f p), (div_lt_one (add_pos f p)).mpr (by linarith)⟩

theorem pair (h : Center n r a w) (hg : b^2 < radiusSq n r a w)
    {x y d e : V m} (h0 : Band a b (sample r x y) d)
    (h1 : Band a b (sample r (advance n x d) d) e) :
    storage n r a w (advance n (advance n x d) e) e ≤
      rate n r a b w * storage n r a w x y := by
  have f := factor_pos h b
  have p := mul_pos h.hn (sub_pos.mpr hg)
  have u := dissipates h h0
  have v := dissipates h h1
  have h2 := estimate h h1
  have hx := mul_nonneg p.le (norm_nonneg e)
  rw [rate,div_mul_eq_mul_div]
  apply (le_div_iff₀ (add_pos f p)).mpr
  have h3 := mul_le_mul_of_nonneg_left u f.le
  have h4 := mul_le_mul_of_nonneg_left v f.le
  have h5 := mul_le_mul_of_nonneg_left (show
      storage n r a w (advance n (advance n x d) e) e ≤
        factor n r a b w * (Q e+Q d) by linarith only [v,hx,h2]) p.le
  linarith only [h3,h4,h5]

theorem exponential (h : Center n r a w) (hg : b^2 < radiusSq n r a w)
    {x y : ℕ → V m}
    (hm : Moves (fun _ => n) x y)
    (hb : ∀ k, Band a b (sample r (x k) (y k)) (y (k+1))) (K : ℕ) :
    storage n r a w (x (2*K)) (y (2*K)) ≤
      rate n r a b w ^ K * storage n r a w (x 0) (y 0) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have h1 := hb (2*k+1)
    rw [hm (2*k)] at h1
    have ht := pair h hg (hb (2*k)) h1
    rw [show 2*(k+1) = 2*k+1+1 by omega, hm (2*k+1), hm (2*k)]
    rw [pow_succ', mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left ih (rate_interval h hg).1.le)

end Impulse.Contrast

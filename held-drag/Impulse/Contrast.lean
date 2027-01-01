module

public import Impulse.Basic

/-! Finite spectral contrast at fixed block length.
The proof uses a polynomial storage identity and two square completions. -/

@[expose] public section

noncomputable section
namespace Impulse.Contrast

variable {m : ℕ}

def excess (r a w : ℝ) := w^2 - a*r

def radiusSq (n r a w : ℝ) :=
  (a-r)^2 - n*(a+r) + 2*n*w - 4*excess r a w

def diag (r a w : ℝ) := r*(a-r) + 2*excess r a w
def det (n r a w : ℝ) := (a-r)*diag r a w - n*(w-r)^2

def storage (n r a w : ℝ) (x y : V m) :=
  (a-r)*Q x + 2*n*(w-r)*dot x y + n*diag r a w*Q y

theorem identity (n r a b w : ℝ) (x y d : V m) :
    storage n r a w (advance n x d) d +
      n*((radiusSq n r a w-b^2)*Q d +
         Q (x-w • (d-y)) + excess r a w*Q (d+y) +
         (b^2*Q d-Q (sample r x y - a • d))) = storage n r a w x y := by
  simp only [storage, advance, radiusSq, diag, excess, sample, norm_sub, norm_add,
    norm_scale, dot_scaleR, dot_scaleL, dot_addL, dot_subR, dot_subL, dot_sym y d, show dot d d = Q d from rfl]
  ring

theorem determinant (n r a w : ℝ) :
    det n r a w = r*radiusSq n r a w + (2*(a+r)-n)*excess r a w := by
  unfold det diag radiusSq excess
  ring

theorem left_square (n r a w : ℝ) (x y : V m) :
    (a-r)*storage n r a w x y =
    Q ((a-r) • x + (n*(w-r)) • y) + n*det n r a w*Q y := by
  simp only [storage, det, norm_add, norm_scale, dot_scaleL, dot_scaleR]
  ring

theorem right_square (n r a w : ℝ) (x y : V m) :
    (n*diag r a w)*storage n r a w x y =
    Q ((n*(w-r)) • x + (n*diag r a w) • y) + n*det n r a w*Q x := by
  simp only [storage, det, norm_add, norm_scale, dot_scaleL, dot_scaleR]
  ring

structure Center (n r a w : ℝ) : Prop where
  hn : 0 < n
  hr : 0 < r
  ha : r < a
  flip : n < 2*(a+r)
  hx : 0 ≤ excess r a w

variable {n r a w b : ℝ}

theorem det_pos (h : Center n r a w) (ht : 0 < radiusSq n r a w) :
    0 < det n r a w := by
  rw [determinant]
  exact add_pos_of_pos_of_nonneg (mul_pos h.hr ht)
    (mul_nonneg (sub_nonneg.mpr h.flip.le) h.hx)

theorem diag_pos (h : Center n r a w) : 0 < diag r a w :=
  add_pos_of_pos_of_nonneg (mul_pos h.hr (sub_pos.mpr h.ha))
    (mul_nonneg (by norm_num) h.hx)

theorem nonnegative (h : Center n r a w) (ht : 0 < radiusSq n r a w)
    (x y : V m) : 0 ≤ storage n r a w x y := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h.ha)
  rw [left_square]
  exact add_nonneg (norm_nonneg _) (mul_nonneg
    (mul_pos h.hn (det_pos h ht)).le (norm_nonneg _))

theorem dissipates (h : Center n r a w) {x y d : V m}
    (hb : Band a b (sample r x y) d) :
    storage n r a w (advance n x d) d + n*(radiusSq n r a w-b^2)*Q d ≤
      storage n r a w x y := by
  have h1 := mul_nonneg h.hn.le (norm_nonneg (x-w • (d-y)))
  have h2 := mul_nonneg h.hn.le (mul_nonneg h.hx (norm_nonneg (d+y)))
  have h3 := mul_nonneg h.hn.le (sub_nonneg.mpr hb)
  linarith only [h1,h2,h3,identity n r a b w x y d]

theorem ledger (h : Center n r a w) {x y : ℕ → V m}
    (hm : Moves (fun _ => n) x y)
    (hb : ∀ k, Band a b (sample r (x k) (y k)) (y (k+1))) (K : ℕ) :
    storage n r a w (x K) (y K) + n*(radiusSq n r a w-b^2) *
      ∑ k ∈ Finset.range K, Q (y (k+1)) ≤ storage n r a w (x 0) (y 0) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [hm k, Finset.sum_range_succ]
    linarith only [ih, dissipates h (hb k)]

theorem endpoint (n r a : ℝ) :
    radiusSq n r a (n/4) = (a+r-n/2)^2 := by
  unfold radiusSq excess
  ring

theorem interior (n u v : ℝ) :
    radiusSq n (v^2) (u^2) (u*v) = (u-v)^2 * ((u+v)^2 - n) := by
  unfold radiusSq excess
  ring

end Impulse.Contrast

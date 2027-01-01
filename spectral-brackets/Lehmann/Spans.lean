module

public import Lehmann.Envelope
public import Mathlib.Analysis.Real.Sqrt

/-! Protected left and right distances from the quadratic envelope. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

structure Spans (s : Spectrum A B w n) (L R : ℝ) : Prop where
  l : 0 < L
  r : 0 < R
  prod : L*R = w*A*B
  diff : R-L = tilt s

variable {s : Spectrum A B w n}

theorem spans_exist (s : Spectrum A B w n) : ∃ L R, Spans s L R := by
  let x := tilt s
  let d := Real.sqrt (x^2 + 4*w*A*B)
  have hA := s.left
  have hB := s.right
  have hw := s.pos
  have hs : d^2 = x^2 + 4*w*A*B := Real.sq_sqrt (by positivity)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hp : 0 < 4*w*A*B := by positivity
  have hl : x < d := by nlinarith
  have hr : -x < d := by nlinarith
  refine ⟨(d-x)/2, (d+x)/2, ⟨by linarith, by linarith, ?_, ?_⟩⟩
  · linarith
  · change (d+x)/2-(d-x)/2 = x
    ring

theorem spans_unique {U V : ℝ} (e : Spans s L R) (f : Spans s U V) :
    L = U ∧ R = V := by
  have h : (L-U)*(R+U) = 0 := by
    linear_combination e.prod - f.prod - U * (e.diff - f.diff)
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos e.r f.l).ne')
  exact ⟨hu, by linarith [e.diff,f.diff]⟩

theorem factor (e : Spans s L R) (t : ℝ) :
    poly A B w (tilt s) t = (L+t)*(R-t) := by
  rw [poly, ← e.prod, ← e.diff]
  ring

theorem left_cap (e : Spans s L R) : L ≤ A := by
  have h := mul_le_mul_of_nonneg_right (tilt_low s) s.left.le
  rw [← e.diff] at h
  apply le_of_mul_le_mul_right _ (add_pos e.r s.left)
  linarith only [e.prod, h]

theorem right_cap (e : Spans s L R) : R ≤ B := by
  have h := mul_le_mul_of_nonneg_right (tilt_high s) s.right.le
  rw [← e.diff] at h
  apply le_of_mul_le_mul_right _ (add_pos e.l s.right)
  linarith only [e.prod, h]

theorem left_guard (e : Spans s L R) : w*A ≤ L := by
  apply le_of_mul_le_mul_right _ s.right
  linarith only [e.prod, mul_le_mul_of_nonneg_left (right_cap e) e.l.le]

theorem right_guard (e : Spans s L R) : w*B ≤ R := by
  apply le_of_mul_le_mul_right _ s.left
  linarith only [e.prod, mul_le_mul_of_nonneg_left (left_cap e) e.r.le]

theorem Q_protected (e : Spans s L R) (hl : -L < t) (hr : t < R) : 0 < Q s t := by
  have ht : inGap A B t := ⟨by linarith [left_cap e], by linarith [right_cap e]⟩
  apply pos_of_mul_pos_right _ (den_pos ht).le
  apply lt_of_lt_of_le _ (floor_poly s ht)
  rw [factor e]
  exact mul_pos (by linarith) (by linarith)

end Lehmann

module

public import Lehmann.Basic

/-! The chord remainder, with the same first inverse moment at every energy. -/

@[expose] public section

noncomputable section
namespace Lehmann

variable {A B w t L R g m h u v : ℝ} {n : ℕ}

def den (A B t : ℝ) : ℝ := (A+t)*(B-t)

def poly (A B w C t : ℝ) : ℝ := w*A*B+C*t-t^2

def slack (s : Spectrum A B w n) (t : ℝ) (i : Fin n) : ℝ :=
  s.a i*t^2*(1+A*s.y i)*(1-B*s.y i)/(1-t*s.y i)

theorem den_pos (ht : inGap A B t) : 0 < den A B t :=
  mul_pos (by linarith [ht.1]) (sub_pos.mpr ht.2)

theorem slack_nn (s : Spectrum A B w n) (ht : inGap A B t) (i : Fin n) :
    0 ≤ slack s t i := by
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (s.wt i) (sq_nonneg t))
    (by linarith [s.lo i])) (sub_nonneg.mpr (s.hi i))) (regular s ht i).le

theorem chord_atom (s : Spectrum A B w n) (ht : inGap A B t) (i : Fin n) :
    den A B t*(s.a i/(1-t*s.y i)) =
      (A*B+(B-A)*t)*s.a i + (A*B*t)*(s.a i*s.y i) - slack s t i := by
  have hd := (regular s ht i).ne'
  unfold den slack
  field_simp
  ring

theorem chord (s : Spectrum A B w n) (ht : inGap A B t) :
    den A B t * Q s t = poly A B w (tilt s) t + ∑ i, slack s t i := by
  rw [Q, mul_sub, Finset.mul_sum]
  simp_rw [chord_atom s ht]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    s.total]
  unfold den poly tilt mu
  ring

theorem floor_poly (s : Spectrum A B w n) (ht : inGap A B t) :
    poly A B w (tilt s) t ≤ den A B t * Q s t := by
  rw [chord s ht]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => slack_nn s ht i)

theorem edge_identity (s : Spectrum A B w n)
    (he : ∀ i, A*s.y i = -1 ∨ B*s.y i = 1) (ht : inGap A B t) :
    den A B t * Q s t = poly A B w (tilt s) t := by
  rw [chord s ht, Finset.sum_eq_zero, add_zero]
  intro i _
  rcases he i with e|e <;> simp [slack, e]

theorem tilt_low (s : Spectrum A B w n) : w*B-A ≤ tilt s := by
  unfold tilt
  linarith only [mul_le_mul_of_nonneg_left (mu_right s) s.left.le]

theorem tilt_high (s : Spectrum A B w n) : tilt s ≤ B-w*A := by
  unfold tilt
  linarith only [mul_le_mul_of_nonneg_left (mu_left s) s.right.le]

theorem floor_at_right (s : Spectrum A B w n) (ht : inGap A B t) (ht0 : 0 ≤ t) :
    (w*B-t)/(B-t) ≤ Q s t := by
  apply (div_le_iff₀ (sub_pos.mpr ht.2)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < A+t by linarith [ht.1])
  have hp := floor_poly s ht
  unfold den poly at hp
  linarith only [hp, mul_le_mul_of_nonneg_right (tilt_low s) ht0]

theorem floor_at_left (s : Spectrum A B w n) (ht : inGap A B t) (ht0 : t ≤ 0) :
    (w*A+t)/(A+t) ≤ Q s t := by
  apply (div_le_iff₀ (by linarith [ht.1] : 0 < A+t)).mpr
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  have hp := floor_poly s ht
  unfold den poly at hp
  linarith only [hp, mul_le_mul_of_nonpos_right (tilt_high s) ht0]

end Lehmann

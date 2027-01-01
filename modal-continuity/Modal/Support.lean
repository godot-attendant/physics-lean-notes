module

public import Modal.Stencil

/-! Radial support in mesh units. A mirrored positive index j is sampled
at distance r+j for a nonnegative particle radius r. -/

@[expose] public section

noncomputable section
namespace Modal

def cardinal (t : ℝ) :=
  if |t| ≤ 1/2 then 3/4 - |t|^2
  else if |t| < 3/2 then (3/2 - |t|)^2 / 2 else 0

theorem first_ghost (r : ℝ) (hr : 0 ≤ r) :
    cardinal (r+1) = if r < 1/2 then (1/2 - r)^2 / 2 else 0 := by
  unfold cardinal
  rw [abs_of_nonneg (by linarith : 0 ≤ r+1), ite_eq_right (by linarith : ¬ r+1 ≤ 1/2)]
  by_cases h : r < 1/2
  · rw [ite_eq_left h, ite_eq_left (by linarith : r+1 < 3/2)]
    ring
  · rw [ite_eq_right h, ite_eq_right (by linarith : ¬ r+1 < 3/2)]

theorem higher_ghost (r j : ℝ) (hr : 0 ≤ r) (hj : 2 ≤ j) :
    cardinal (r+j) = 0 := by
  unfold cardinal
  rw [abs_of_nonneg (by linarith : 0 ≤ r+j), ite_eq_right (by linarith : ¬ r+j ≤ 1/2),
      ite_eq_right (by linarith : ¬ r+j < 3/2)]

theorem left_ghost_eq (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1/2) :
    (cardinal (r+1) : ℂ) = leftWeight (r : ℂ) := by
  rw [first_ghost r hr, ite_eq_left hr']
  unfold leftWeight
  push_cast
  ring

end Modal

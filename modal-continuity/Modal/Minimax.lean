module

public import Modal.Orbit
public import Modal.Meridian
public import Mathlib.Analysis.Complex.Basic

/-!
On four distinct corners, determine the smallest possible worst edge
error over all complex values of an instantaneous charge.
-/

@[expose] public section

noncomputable section
namespace Modal

def fits (f g h k : ℂ) (r : ℝ) : Prop :=
  ∃ a b c d : ℂ,
    ‖b-a+f‖ ≤ r ∧ ‖c-b+g‖ ≤ r ∧ ‖d-c+h‖ ≤ r ∧ ‖a-d+k‖ ≤ r

theorem four_bound (x y z w : ℂ) (r : ℝ)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ‖(x+y+z+w)/4‖ ≤ r := by
  rw [norm_div, show ‖(4:ℂ)‖ = (4:ℝ) by norm_num, div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  linarith [norm_add_le x y, norm_add_le (x+y) z, norm_add_le (x+y+z) w]

/-- The average circulation is achievable on every edge simultaneously.
The equality is sharp for one cycle, without imposing other trajectories. -/
theorem four_minimax (f g h k : ℂ) (r : ℝ) :
    fits f g h k r ↔ ‖(f+g+h+k)/4‖ ≤ r := by
  constructor
  · rintro ⟨a,b,c,d,h₁,h₂,h₃,h₄⟩
    have bound := four_bound _ _ _ _ _ h₁ h₂ h₃ h₄
    rw [show b-a+f+(c-b+g)+(d-c+h)+(a-d+k) = f+g+h+k by ring] at bound
    exact bound
  · intro hr
    let t := (f+g+h+k)/4
    refine ⟨0,t-f,2*t-f-g,3*t-f-g-h,?_,?_,?_,?_⟩
    · rw [show t-f-0+f = t by ring]
      exact hr
    · rw [show 2*t-f-g-(t-f)+g = t by ring]
      exact hr
    · rw [show 3*t-f-g-h-(2*t-f-g)+h = t by ring]
      exact hr
    · rw [show 0-(3*t-f-g-h)+k = t by unfold t; ring]
      exact hr

theorem meridian_minimax (f g h k : ℂ) (hs : f+g+h+k = 1/256) (r : ℝ) :
    fits f g h k r ↔ 1/1024 ≤ r := by
  rw [four_minimax, hs, norm_div, norm_div]
  norm_num

theorem angular_minimax (f g h k : ℂ) (hs : f+g+h+k = (165/51232)*Complex.I) (r : ℝ) :
    fits f g h k r ↔ 165/204928 ≤ r := by
  rw [four_minimax, hs, norm_div, norm_mul, norm_div, Complex.norm_I]
  norm_num

namespace Orbit

/-- Unconditional optimum for the actual deposited divergence on path A. -/
theorem path_optimal (r : ℝ) :
    fits (flux 4 0 0 ⟨minus,plus,1⟩)
         (flux 4 0 (1/4) ⟨plus,plus,plus⟩)
         (flux 4 (1/4) (1/4) ⟨plus,minus,1⟩)
         (flux 4 (1/4) 0 ⟨minus,minus,minus⟩) r ↔ 165/204928 ≤ r := by
  apply angular_minimax
  simpa only [cycle, defect, sub_zero, zero_add] using witness (fun _ _ => 0)

end Orbit

namespace Meridian

/-- Unconditional optimum for the actual deposited divergence on path B. -/
theorem path_optimal (r : ℝ) :
    fits
      (flux (step 0 0 (1/4) (-3/8) .right .r)
            (step 0 0 (1/4) (-3/8) .right .l) (-1) (-1))
      (flux (step 0 (1/4) (-3/8) (-3/8) .stay .c)
            (step 0 (1/4) (-3/8) (-3/8) .stay .ll) (-1) (-1))
      (flux (step (1/4) (1/4) (-3/8) (1/4) .left .c)
            (step (1/4) (1/4) (-3/8) (1/4) .left .ll) (-1) (-1))
      (flux (step (1/4) 0 (1/4) (1/4) .stay .r)
            (step (1/4) 0 (1/4) (1/4) .stay .l) (-1) (-1)) r ↔ 1/1024 ≤ r := by
  apply meridian_minimax
  simpa only [path, edge, sub_zero, zero_add] using axis_loop (fun _ _ => 0)

end Meridian
end Modal

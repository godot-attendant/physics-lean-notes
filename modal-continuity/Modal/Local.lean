module

public import Modal.Stencil
public import Modal.Phase

/-! The local equation before applying the axis boundary conditions. -/

@[expose] public section

noncomputable section
namespace Modal

def Sweep.w (s : Sweep) : Shape := s.x.mul s.y
def Sweep.axial (s : Sweep) (p : Phase) := s.l.scale (p.mid * s.y.avg)
def Sweep.radial (s : Sweep) (p : Phase) := s.r.scale (p.mid * s.x.avg)

def balance (w : Shape) (p : Phase) (l r : Faces) (T : ℂ) :=
  delta w p + l.div + r.div - T

def Sweep.residual (s : Sweep) (p : Phase) (T : ℂ) :=
  balance s.w p (s.axial p) (s.radial p) T

theorem radial_div (s : Sweep) (p : Phase) (hs : s.valid) :
    (s.radial p).div = -p.mid * s.x.avg * s.y.diff := by
  rw [Sweep.radial, div_scale, hs.2]
  ring

theorem local_identity (s : Sweep) (p : Phase) (hs : s.valid) (T : ℂ) :
    s.residual p T = turn s.w p - T := by
  unfold Sweep.residual balance Sweep.axial
  rw [div_scale, hs.1, radial_div _ _ hs, split, Sweep.w, product_rule]
  ring

theorem unreflected_iff (s : Sweep) (p : Phase) (hs : s.valid) (T : ℂ) :
    s.residual p T = 0 ↔ T = turn s.w p := by
  rw [local_identity _ _ hs, sub_eq_zero, eq_comm]

theorem unreflected_defect (s : Sweep) (p : Phase) (hs : s.valid) (k : ℂ) :
    s.residual p (k * turn s.w p) = (1 - k) * turn s.w p := by
  rw [local_identity _ _ hs]
  ring

theorem unreflected_zero_iff (s : Sweep) (p : Phase) (hs : s.valid) (k : ℂ) :
    s.residual p (k * turn s.w p) = 0 ↔ k = 1 ∨ turn s.w p = 0 := by
  rw [unreflected_defect _ _ hs, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℂ)) (b := k)]

/-- Single theorem from the two quadratic stencils and the half-angle
factors to the normalized defect for the given angular amplitude. -/
theorem scalar_stencil (a b c d : ℂ) (sx sy : Shift) (i j : Cell)
    (h : HalfStep) (m : ℕ) (q μ p r : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) :
    let s := quadratic a b c d sx sy i j
    s.residual (h.phase m) (angularDiv q μ (angular q μ p r (h.raw m s.w))) =
      (1 - p / r) * turn s.w (h.phase m) := by
  dsimp only
  rw [projected_source _ _ _ _ _ _ _ hq hμ]
  exact unreflected_defect _ _ (quadratic_valid _ _ _ _ _ _ _ _) _

/-- For a nonzero physical mode and nonzero charge scale, exactly one
dimensional azimuthal current achieves a prescribed source. -/
theorem current_iff (q μ J T : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) :
    angularDiv q μ J = T ↔ J = q * T / (Complex.I * μ) := by
  unfold angularDiv
  rw [div_eq_iff hq, eq_div_iff (mul_ne_zero Complex.I_ne_zero hμ),
      mul_comm (Complex.I * μ) J, mul_comm T q]

end Modal

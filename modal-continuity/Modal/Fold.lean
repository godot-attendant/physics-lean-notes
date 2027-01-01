module

public import Modal.Local
public import Mathlib.Tactic.LinearCombination

/-! Positive rings affected by the mirrored cells.
Coefficient a multiplies a scalar ghost. Coefficient b multiplies
a reflected radial face. Reflection interchanges low and high faces. -/

@[expose] public section

noncomputable section
namespace Modal

def Shape.combine (u v : Shape) (a : ℂ) : Shape :=
  ⟨u.a + a * v.a, u.b + a * v.b⟩

def Faces.combine (u v : Faces) (a : ℂ) : Faces :=
  ⟨u.lo + a * v.lo, u.hi + a * v.hi⟩

theorem div_combine (u v : Faces) (a : ℂ) :
    (u.combine v a).div = u.div + a * v.div := by
  unfold Faces.div Faces.combine
  ring

theorem div_reflect (f : Faces) : f.reflect.div = -f.div := by
  unfold Faces.reflect Faces.div
  ring

theorem delta_combine (u v : Shape) (p : Phase) (a : ℂ) :
    delta (u.combine v a) p = delta u p + a * delta v p := by
  unfold Shape.combine delta
  ring

def foldBalance (u v : Sweep) (p : Phase) (a b T : ℂ) :=
  balance (u.w.combine v.w a) p ((u.axial p).combine (v.axial p) a)
    ((u.radial p).combine (v.radial p).reflect b) T

def required (u v : Sweep) (p : Phase) (a b : ℂ) :=
  turn u.w p + a * turn v.w p - (a + b) * (v.radial p).div

theorem reflected_identity (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid)
    (a b T : ℂ) :
    foldBalance u v p a b T = required u v p a b - T := by
  have h (s : Sweep) (hs : s.valid) :
      delta s.w p + (s.axial p).div + (s.radial p).div = turn s.w p := by
    simpa only [Sweep.residual, balance, sub_zero] using local_identity s p hs 0
  unfold foldBalance balance required
  rw [delta_combine, div_combine, div_combine, div_reflect, ← h u hu, ← h v hv]
  ring

theorem reflected_iff (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid)
    (a b T : ℂ) :
    foldBalance u v p a b T = 0 ↔ T = required u v p a b := by
  rw [reflected_identity _ _ _ hu hv, sub_eq_zero, eq_comm]

theorem folded_current_iff (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid)
    (a b q μ J : ℂ) (hq : q ≠ 0) (hμ : μ ≠ 0) :
    foldBalance u v p a b (angularDiv q μ J) = 0 ↔
      J = q * required u v p a b / (Complex.I * μ) := by
  rw [reflected_iff _ _ _ hu hv, current_iff _ _ _ _ hq hμ]

/-- In the pinned source a = b = -1, for each positive mode. -/
theorem source_fold (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid) (k : ℂ) :
    foldBalance u v p (-1) (-1) (k * turn (u.w.minus v.w) p) =
    (1 - k) * turn (u.w.minus v.w) p + 2 * (v.radial p).div := by
  rw [reflected_identity _ _ _ hu hv, required, turn_sub]
  ring

theorem fixed_faces (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid) :
    foldBalance u v p (-1) (-1) (turn (u.w.minus v.w) p + 2 * (v.radial p).div) = 0 := by
  rw [reflected_iff _ _ _ hu hv, required, turn_sub]
  ring

/-- A turn-only source works exactly when the face reflection is oriented
oppositely to the scalar reflection or this particular ghost has no flux divergence. -/
theorem orientation_iff (u v : Sweep) (p : Phase) (hu : u.valid) (hv : v.valid)
    (a b : ℂ) :
    foldBalance u v p a b (turn u.w p + a * turn v.w p) = 0 ↔
    b = -a ∨ (v.radial p).div = 0 := by
  rw [reflected_identity _ _ _ hu hv, required,
    show turn u.w p + a * turn v.w p - (a + b) * (v.radial p).div -
      (turn u.w p + a * turn v.w p) = -((b + a) * (v.radial p).div) by ring,
    neg_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg]

def axisT (firstR firstT : ℂ) := -(4 * Complex.I * firstR + firstT) / 3
def axisR (firstR t : ℂ) := 2 * Complex.I * t - firstR

/-- These are the two algebraic conditions imposed for mode one at
the axis. No division by the zero radius or regularity assertion is involved. -/
theorem axis_pair (f g t r : ℂ) :
    3 * t + 4 * Complex.I * f + g = 0 ∧ (r + f) / 2 = Complex.I * t ↔
    t = axisT f g ∧ r = axisR f t := by
  unfold axisT axisR
  constructor
  · rintro ⟨ht, hr⟩
    constructor
    · rw [eq_div_iff (by norm_num : (3 : ℂ) ≠ 0)]
      linear_combination ht
    · rw [div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)] at hr
      linear_combination hr
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

end Modal

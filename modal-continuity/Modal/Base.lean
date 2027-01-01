module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Exact arithmetic for a single scalar cylindrical deposition.

Each ordinary node is weighted by its (absolute) radial coordinate.
The common nonzero-mode factor 2 times the particle charge and the
inverse reference volume is suppressed. Time and mesh spacings are
absorbed in face fluxes. See the equations in the paper.
-/

@[expose] public section

noncomputable section

namespace Modal

/-- The two temporal samples of one factor of the tensor-product shape. -/
structure Shape where
  a : ℂ
  b : ℂ

def Shape.diff (x : Shape) := x.b - x.a
def Shape.avg (x : Shape) := (x.b + x.a) / 2
def Shape.mul (x y : Shape) : Shape := ⟨x.a * y.a, x.b * y.b⟩
def Shape.minus (x y : Shape) : Shape := ⟨x.a - y.a, x.b - y.b⟩

/-- Old, new and shared angular factors, all at the same mode. -/
structure Phase where
  old : ℂ
  new : ℂ
  mid : ℂ

def delta (w : Shape) (p : Phase) := w.b * p.new - w.a * p.old
def turn (w : Shape) (p : Phase) :=
  w.b * (p.new - p.mid) - w.a * (p.old - p.mid)

theorem product_rule (x y : Shape) :
    (x.mul y).diff = x.diff * y.avg + x.avg * y.diff := by
  unfold Shape.mul Shape.diff Shape.avg
  ring

theorem split (w : Shape) (p : Phase) :
    delta w p = p.mid * w.diff + turn w p := by
  unfold delta Shape.diff turn
  ring

theorem turn_sub (u v : Shape) (p : Phase) :
    turn (u.minus v) p = turn u p - turn v p := by
  unfold Shape.minus turn
  ring

theorem delta_sub (u v : Shape) (p : Phase) :
    delta (u.minus v) p = delta u p - delta v p := by
  unfold Shape.minus delta
  ring

end Modal

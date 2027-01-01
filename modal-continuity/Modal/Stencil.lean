module

public import Modal.Base

/-!
The five-point storage used for each one-dimensional sweep. The old
quadratic shape is centred, and the new centre can move at most one
node. The two sweeps run in opposite directions. All coefficients
are complex to avoid nonessential casts. Actual splines are real.
-/

@[expose] public section

noncomputable section

namespace Modal

inductive Cell where | ll | l | c | r | rr
inductive Shift where | left | stay | right

structure Line where
  ll : ℂ
  l : ℂ
  c : ℂ
  r : ℂ
  rr : ℂ

def Line.atCell (s : Line) : Cell → ℂ
  | .ll => s.ll
  | .l => s.l
  | .c => s.c
  | .r => s.r
  | .rr => s.rr

def Line.total (s : Line) := s.ll + s.l + s.c + s.r + s.rr

def Line.change (u v : Line) : Line :=
  ⟨v.ll - u.ll, v.l - u.l, v.c - u.c, v.r - u.r, v.rr - u.rr⟩

def leftWeight (d : ℂ) := (d^2 - d + 1/4) / 2
def centerWeight (d : ℂ) := 3/4 - d^2
def rightWeight (d : ℂ) := (d^2 + d + 1/4) / 2

def spline (d : ℂ) : Shift → Line
  | .left => ⟨leftWeight d, centerWeight d, rightWeight d, 0, 0⟩
  | .stay => ⟨0, leftWeight d, centerWeight d, rightWeight d, 0⟩
  | .right => ⟨0, 0, leftWeight d, centerWeight d, rightWeight d⟩

theorem spline_mass (d : ℂ) (s : Shift) : (spline d s).total = 1 := by
  cases s <;> simp only [spline, Line.total, leftWeight, centerWeight, rightWeight] <;> ring

theorem spline_change_zero (a b : ℂ) (s : Shift) :
    ((spline a .stay).change (spline b s)).total = 0 := by
  have aux (u v : Line) : (u.change v).total = v.total - u.total := by
    unfold Line.change Line.total
    ring
  rw [aux, spline_mass, spline_mass, sub_self]

structure Faces where
  lo : ℂ
  hi : ℂ

def Faces.div (f : Faces) := f.hi - f.lo
def Faces.scale (z : ℂ) (f : Faces) : Faces := ⟨z * f.lo, z * f.hi⟩
def Faces.reflect (f : Faces) : Faces := ⟨f.hi, f.lo⟩
def Faces.minus (f g : Faces) : Faces := ⟨f.lo - g.lo, f.hi - g.hi⟩

theorem div_scale (z : ℂ) (f : Faces) : (f.scale z).div = z * f.div := by
  unfold Faces.scale Faces.div
  ring

/-- Longitudinal face recurrence, starting on the left. -/
def leftScan (d : Line) : Cell → Faces
  | .ll => ⟨0, -d.ll⟩
  | .l => ⟨-d.ll, -d.ll - d.l⟩
  | .c => ⟨-d.ll - d.l, -d.ll - d.l - d.c⟩
  | .r => ⟨-d.ll - d.l - d.c, -d.ll - d.l - d.c - d.r⟩
  | .rr => ⟨-d.ll - d.l - d.c - d.r, 0⟩

/-- Radial face recurrence after multiplication by absolute half-index,
starting at the outer edge of the stencil. -/
def suffix (d : Line) : Cell → Faces
  | .ll => ⟨0, d.rr + d.r + d.c + d.l⟩
  | .l => ⟨d.rr + d.r + d.c + d.l, d.rr + d.r + d.c⟩
  | .c => ⟨d.rr + d.r + d.c, d.rr + d.r⟩
  | .r => ⟨d.rr + d.r, d.rr⟩
  | .rr => ⟨d.rr, 0⟩

theorem div_leftScan (d : Line) (hz : d.total = 0) (i : Cell) :
    (leftScan d i).div = -d.atCell i := by
  cases i <;> simp only [leftScan, Faces.div, Line.atCell]
  · ring
  · ring
  · ring
  · ring
  · unfold Line.total at hz
    calc
      _ = d.total - d.rr := by unfold Line.total; ring
      _ = _ := by unfold Line.total; rw [hz, zero_sub]

theorem div_suffix (d : Line) (hz : d.total = 0) (i : Cell) :
    (suffix d i).div = -d.atCell i := by
  cases i <;> simp only [suffix, Faces.div, Line.atCell]
  · calc
      _ = d.total - d.ll := by unfold Line.total; ring
      _ = _ := by rw [hz, zero_sub]
  · ring
  · ring
  · ring
  · ring

/-- The radial iteration has the form
J_lo = (r_hi / r_lo) J_hi + d / r_lo in units of the timestep.
This lemma also applies to absolute half-indices below the axis. -/
theorem radial_step (lo hi current d : ℂ) (hlo : lo ≠ 0) :
    lo * (current * (hi / lo) + d / lo) = hi * current + d := by
  field_simp

structure Sweep where
  x : Shape
  y : Shape
  l : Faces
  r : Faces

def Sweep.valid (s : Sweep) : Prop :=
  s.l.div = -s.x.diff ∧ s.r.div = -s.y.diff

def makeSweep (u v w z : Line) (i j : Cell) : Sweep :=
  ⟨⟨u.atCell i, v.atCell i⟩, ⟨w.atCell j, z.atCell j⟩,
    leftScan (u.change v) i, suffix (w.change z) j⟩

theorem sweep_valid (u v w z : Line) (i j : Cell)
    (hx : (u.change v).total = 0) (hy : (w.change z).total = 0) :
    (makeSweep u v w z i j).valid := by
  constructor
  · change (leftScan (u.change v) i).div = -(v.atCell i - u.atCell i)
    rw [div_leftScan _ hx]
    cases i <;> rfl
  · change (suffix (w.change z) j).div = -(z.atCell j - w.atCell j)
    rw [div_suffix _ hy]
    cases j <;> rfl

def quadratic (a b c d : ℂ) (sx sy : Shift) (i j : Cell) :=
  makeSweep (spline a .stay) (spline b sx) (spline c .stay) (spline d sy) i j

theorem quadratic_valid (a b c d : ℂ) (sx sy : Shift) (i j : Cell) :
    (quadratic a b c d sx sy i j).valid :=
  sweep_valid _ _ _ _ _ _ (spline_change_zero _ _ _) (spline_change_zero _ _ _)

end Modal

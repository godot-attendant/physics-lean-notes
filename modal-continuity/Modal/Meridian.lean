module

public import Modal.Radial

/-! An independent obstruction with strictly constant angle. -/

@[expose] public section

noncomputable section
namespace Modal.Meridian
open Radial (phase no_turn)

/-- The divergence of the specified two folded currents on a fixed ray.
There is no azimuthal source. The phase is one. -/
def flux (u v : Sweep) (a b : ℂ) :=
  ((u.axial phase).combine (v.axial phase) a).div +
  ((u.radial phase).combine (v.radial phase).reflect b).div

theorem flux_formula (u v : Sweep) (hu : u.valid) (hv : v.valid) (a b : ℂ) :
    flux u v a b =
      -u.w.diff - a * v.w.diff + (a+b) * v.x.avg * v.y.diff := by
  have h := reflected_identity u v phase hu hv a b 0
  rw [required, no_turn, no_turn, radial_div _ _ hv] at h
  unfold foldBalance balance at h
  unfold flux
  rw [show ((u.axial phase).combine (v.axial phase) a).div +
      ((u.radial phase).combine (v.radial phase).reflect b).div =
      (delta (u.w.combine v.w a) phase + ((u.axial phase).combine (v.axial phase) a).div +
      ((u.radial phase).combine (v.radial phase).reflect b).div - 0) -
      delta (u.w.combine v.w a) phase by ring, h]
  unfold delta Shape.combine phase Shape.diff
  ring

/-- The change of the proposed charge and the currents on a step.
The four corners use I and O for the inner and outer radius. -/
def edge (C : ℂ → ℂ → ℂ) (x y r s a b : ℂ) (u v : Sweep) :=
  C y s - C x r + flux u v a b

def step (x y r s : ℂ) (sy : Shift) (j : Cell) :=
  quadratic x y r s .stay sy .c j

theorem step_valid (x y r s : ℂ) (sy : Shift) (j : Cell) :
    (step x y r s sy j).valid := quadratic_valid _ _ _ _ _ _ _ _

def path (C : ℂ → ℂ → ℂ) (x y a b : ℂ) :=
  edge C x x (1/4) (5/8) a b
    (step x x (1/4) (-3/8) .right .r) (step x x (1/4) (-3/8) .right .l) +
  edge C x y (5/8) (5/8) a b
    (step x y (-3/8) (-3/8) .stay .c) (step x y (-3/8) (-3/8) .stay .ll) +
  edge C y y (5/8) (1/4) a b
    (step y y (-3/8) (1/4) .left .c) (step y y (-3/8) (1/4) .left .ll) +
  edge C y x (1/4) (1/4) a b
    (step y x (1/4) (1/4) .stay .r) (step y x (1/4) (1/4) .stay .l)

theorem step_formula (x y r s : ℂ) (sy : Shift) (j k : Cell) (a b : ℂ) :
    let u := step x y r s sy j
    let v := step x y r s sy k
    flux u v a b = -u.w.diff - a * v.w.diff + (a+b) * v.x.avg * v.y.diff :=
  flux_formula _ _ (step_valid _ _ _ _ _ _) (step_valid _ _ _ _ _ _) _ _

theorem path_value (C : ℂ → ℂ → ℂ) (x y a b : ℂ) :
    path C x y a b = (a+b) * (centerWeight y - centerWeight x) / 32 := by
  unfold path edge
  simp only [step_formula]
  simp only [step, quadratic, makeSweep, Sweep.w, Shape.diff, Shape.avg, Shape.mul,
             spline, Line.atCell, leftWeight, centerWeight, rightWeight]
  ring

theorem axis_loop (C : ℂ → ℂ → ℂ) :
    path C 0 (1/4) (-1) (-1) = 1/256 := by
  rw [path_value]
  unfold centerWeight
  ring

theorem path_zero_iff (C : ℂ → ℂ → ℂ) (a b : ℂ) :
    path C 0 (1/4) a b = 0 ↔ b = -a := by
  rw [path_value, show (a+b) * (centerWeight (1/4) - centerWeight 0) / 32 =
         (b+a) * (-(1/512)) by unfold centerWeight; ring, mul_eq_zero]
  norm_num [add_eq_zero_iff_eq_neg]

end Modal.Meridian

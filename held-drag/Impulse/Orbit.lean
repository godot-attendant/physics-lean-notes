module

public import Impulse.Resistance

/-! Planar trajectories with a fixed turn and a fixed radial multiplier.
The symbols c and R are the real part and the squared modulus. -/

@[expose] public section

noncomputable section
namespace Impulse.Orbit

open Resistance

def spin (c s : ℝ) (e : Plane) : Plane :=
  ![c*e 0 - s*e 1, s*e 0 + c*e 1]

def axis (c s : ℝ) : ℕ → Plane
  | 0 => ![1, 0]
  | k+1 => spin c s (axis c s k)

def x (n c s : ℝ) (k : ℕ) : Plane := n • axis c s (k+1)
def y (c s : ℝ) (k : ℕ) : Plane := axis c s k - axis c s (k+1)

def gap (c R : ℝ) := 1 - 2*c + R
def signal (n r c R : ℝ) := n^2*R + 2*n*r*(c-R) + r^2*gap c R
def work (n r c R : ℝ) := n*R*(1-c) + r*c*gap c R
def cost (n r a c R : ℝ) :=
  signal n r c R - 2*a*work n r c R + a^2*(gap c R*R)

theorem spin_norm (c s : ℝ) (e : Plane) :
    Q (spin c s e) = (c^2+s^2)*Q e := by
  simp [q2, spin]
  ring

theorem spin_dot (c s : ℝ) (e : Plane) :
    dot e (spin c s e) = c*Q e := by
  simp [dot2, q2, spin]
  ring

theorem spin_diff (c s : ℝ) (e f : Plane) :
    spin c s (e-f) = spin c s e - spin c s f := by
  funext i
  fin_cases i <;> simp [spin] <;> ring

theorem step_y (c s : ℝ) (k : ℕ) : y c s (k+1) = spin c s (y c s k) := by
  unfold y
  rw [spin_diff]
  rfl

theorem dynamics (n c s : ℝ) : Moves (fun _ => n) (x n c s) (y c s) := by
  intro k
  funext i
  simp only [x,y,advance,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

variable {c s R : ℝ}

theorem axis_norm (h : c^2+s^2=R) (k : ℕ) : Q (axis c s k) = R^k := by
  induction k with
  | zero => simp [axis,q2]
  | succ k ih =>
    rw [axis,spin_norm,h,ih,pow_succ,mul_comm]

theorem x_norm (n : ℝ) (h : c^2+s^2=R) (k : ℕ) :
    Q (x n c s k) = n^2*R*R^k := by
  rw [x,norm_scale,axis_norm h,pow_succ]
  ring

theorem y_norm (h : c^2+s^2=R) (k : ℕ) :
    Q (y c s k) = gap c R*R^k := by
  have hd : dot (axis c s k) (axis c s (k+1)) = c*R^k := by
    rw [axis,spin_dot,axis_norm h]
  rw [y,norm_sub,hd,axis_norm h,axis_norm h,pow_succ]
  unfold gap
  ring

theorem sample_norm (n r : ℝ) (h : c^2+s^2=R) (k : ℕ) :
    Q (sample r (x n c s k) (y c s k)) = signal n r c R*R^k := by
  have hd : dot (axis c s (k+1)) (axis c s k) = c*R^k := by
    rw [dot_sym,axis,spin_dot,axis_norm h]
  have hi : dot (x n c s k) (y c s k) = n*(c-R)*R^k := by
    rw [x,y,dot_scaleL,dot_subR,hd,← Q,axis_norm h,pow_succ]
    ring
  rw [sample,norm_add,dot_scaleR,hi,x_norm n h,norm_scale,y_norm h]
  unfold signal
  ring

theorem sample_work (n r : ℝ) (h : c^2+s^2=R) (k : ℕ) :
    dot (sample r (x n c s k) (y c s k)) (y c s (k+1)) =
      work n r c R*R^k := by
  have h1 : dot (y c s k) (y c s (k+1)) = c*(gap c R*R^k) := by
    rw [step_y,spin_dot,y_norm h]
  have h2 : dot (x n c s k) (y c s (k+1)) = n*(1-c)*R^(k+1) := by
    rw [x,y,dot_scaleL,dot_subR,← Q,show axis c s (k+1+1) = spin c s (axis c s (k+1)) from rfl,spin_dot,axis_norm h]
    ring
  rw [sample,dot_addL,dot_scaleL,h1,h2,pow_succ]
  unfold work
  ring

theorem error (n r a : ℝ) (h : c^2+s^2=R) (k : ℕ) :
    Q (sample r (x n c s k) (y c s k) - a • y c s (k+1)) = cost n r a c R*R^k := by
  rw [norm_sub,norm_scale,dot_scaleR,sample_norm n r h,sample_work n r h,
    y_norm h,pow_succ]
  unfold cost
  ring

end Impulse.Orbit

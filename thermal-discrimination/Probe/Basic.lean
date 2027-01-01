module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! Binary experiments, endpoint norms and the two-scalar optimization problem. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

structure Split (x y : ℝ) : Prop where
  left : 0 ≤ x
  right : 0 ≤ y
  total : x+y=1

theorem Split.swap (e : Split x y) : Split y x := ⟨e.right,e.left,(add_comm y x).trans e.total⟩

theorem Split.mul (e : Split x y) : 0 ≤ x*y := mul_nonneg e.left e.right

theorem pureL : Split 1 0 := ⟨zero_le_one,le_rfl,add_zero _⟩

theorem pureR : Split 0 1 := pureL.swap

def AtTop (f : ℝ → ℝ → ℝ) (m : ℝ) :=
  (∀ x y, Split x y → f x y ≤ m) ∧ ∃ x y, Split x y ∧ f x y = m

theorem top_unique {f : ℝ → ℝ → ℝ} (a : AtTop f m) (b : AtTop f l) : m = l := by
  obtain ⟨x,y,e,w⟩ := a.2
  obtain ⟨r,s,k,h⟩ := b.2
  exact le_antisymm (w ▸ b.1 x y e) (h ▸ a.1 r s k)

def curvature (a d g : ℝ) := max 0 (g^2-max (a*d) 0)

def root (A D U x y : ℝ) := Real.sqrt ((A*x+D*y)^2+4*U*x*y)

def curve (A B C D U x y : ℝ) := B*x+C*y+root A D U x y

def assist (a b c d g : ℝ) := curve |a| |b| |c| |d| (curvature a d g)

def rad (a d g x y : ℝ) := Real.sqrt ((a*x-d*y)^2+4*g^2*x*y)
def corner (a d g x y : ℝ) := max |a*x+d*y| (rad a d g x y)

def solo (a b c d g x y : ℝ) :=
  corner (a*x+c*y) (b*x+d*y) (g*Real.sqrt (x*y)) 1 1

theorem root_sq (e : Split x y) (h : 0 ≤ U) (A D : ℝ) :
    (root A D U x y)^2 = (A*x+D*y)^2+4*U*x*y := by
  have hx := e.left
  have hy := e.right
  exact Real.sq_sqrt (by positivity)

theorem rad_sq (e : Split x y) (a d g : ℝ) :
    (rad a d g x y)^2 = (a*x-d*y)^2+4*g^2*x*y := by
  have hx := e.left
  have hy := e.right
  exact Real.sq_sqrt (by positivity)

theorem root_pos (A D U x y : ℝ) : 0 ≤ root A D U x y := Real.sqrt_nonneg _

theorem rad_pos (a d g x y : ℝ) : 0 ≤ rad a d g x y := Real.sqrt_nonneg _

theorem mono_L (p : 0 ≤ A) (B C D U : ℝ) : curve A B C D U 1 0 = A+B := by
  simp [curve,root,Real.sqrt_sq p,add_comm]

theorem mono_R (p : 0 ≤ D) (A B C U : ℝ) : curve A B C D U 0 1 = D+C := by
  simp [curve,root,Real.sqrt_sq p,add_comm]

theorem rev_curve (A B C D U x y : ℝ) :
    curve D C B A U y x = curve A B C D U x y := by
  unfold curve root
  rw [add_comm (C*y),add_comm (D*y),show 4*U*y*x=4*U*x*y by ring]

theorem abs_product (a b : ℝ) : |a| *|b| = 2*max (a*b) 0-a*b := by
  rw [← abs_mul]
  rcases le_total 0 (a*b) with e|e
  · rw [max_eq_left e,abs_of_nonneg e];ring
  · rw [max_eq_right e,abs_of_nonpos e];ring

end Probe

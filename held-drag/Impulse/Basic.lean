module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-! Squared Euclidean length on arbitrarily many real channels. -/

@[expose] public section

noncomputable section
namespace Impulse

abbrev V (m : ℕ) := Fin m → ℝ

variable {m : ℕ}

def dot (x y : V m) := ∑ i, x i * y i
def Q (x : V m) := dot x x

theorem dot_sym (x y : V m) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_subL (x y u : V m) : dot (x-y) u = dot x u - dot y u := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]

theorem dot_subR (x y u : V m) : dot u (x-y) = dot u x - dot u y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

theorem dot_addL (x y u : V m) : dot (x+y) u = dot x u + dot y u := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_addR (x y u : V m) : dot u (x+y) = dot u x + dot u y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_scaleL (c : ℝ) (x y : V m) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_scaleR (c : ℝ) (x y : V m) : dot x (c • y) = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_left_comm]

theorem norm_nonneg (x : V m) : 0 ≤ Q x :=
  by unfold Q dot; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem norm_zero (x : V m) : Q x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hh : ∀ i ∈ Finset.univ, x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (x i))).mp h
    funext i
    simpa using hh i (Finset.mem_univ i)
  · rintro rfl
    simp [Q, dot]

theorem norm_scale (c : ℝ) (x : V m) : Q (c • x) = c^2 * Q x := by
  simp only [Q, dot_scaleL, dot_scaleR]
  ring

theorem norm_add (x y : V m) : Q (x+y) = Q x + 2*dot x y + Q y := by
  simp only [Q, dot_addR, dot_sym]
  ring

theorem norm_sub (x y : V m) : Q (x-y) = Q x - 2*dot x y + Q y := by
  simp only [Q, dot_subR, dot_sym]
  ring

/-- The slip used to compute the exchange at an integer step. -/
def sample (r : ℝ) (x y : V m) := x + r • y
def advance (n : ℝ) (x d : V m) := x - n • d

/-- Upper drag bound in reciprocal form. -/
def Passive (p : ℝ) (s d : V m) := p * Q d ≤ dot s d

/-- Center and radius of the interval of admissible inverse gains. -/
def Band (a b : ℝ) (s d : V m) := Q (s - a • d) ≤ b^2 * Q d

def Moves (n : ℕ → ℝ) (x y : ℕ → V m) :=
  ∀ k, x (k+1) = advance (n k) (x k) (y (k+1))

end Impulse

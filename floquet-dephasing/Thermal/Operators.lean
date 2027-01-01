module

public import Thermal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic

/-! The two dissipators are derived from their matrix products.
The matrix element at row i and column j is stored as a function. -/

@[expose] public section

noncomputable section
namespace Thermal
open scoped ComplexConjugate

abbrev Op (ι : Type*) := ι → ι → ℂ

namespace Op
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def mul (a b : Op ι) : Op ι := fun i j => ∑ k, a i k * b k j
def adj (a : Op ι) : Op ι := fun i j => conj (a j i)

def dissipator (a ρ : Op ι) : Op ι := fun i j =>
  mul (mul a ρ) (adj a) i j -
  (mul (mul (adj a) a) ρ i j + mul ρ (mul (adj a) a) i j)/2

def diagonal (d : ι → ℝ) : Op ι := fun i j => if i = j then ↑(d i) else 0
def unitOp (a b : ι) : Op ι := fun i j => if i = a then if j = b then 1 else 0 else 0

omit [Fintype ι] in
theorem adj_diagonal (d : ι → ℝ) : adj (diagonal d) = diagonal d := by
  funext i j
  by_cases h : i = j
  · subst j
    simp [adj, diagonal]
  · simp [adj,diagonal,h,Ne.symm h]

omit [Fintype ι] in
theorem adj_unit (a b : ι) : adj (unitOp a b) = unitOp b a := by
  funext i j
  by_cases hi : i = b <;> by_cases hj : j = a <;> simp [adj, unitOp, hi, hj]

theorem diag_left (d : ι → ℝ) (x : Op ι) (i j : ι) :
    mul (diagonal d) x i j = ↑(d i) * x i j := by
  simp [mul,diagonal,ite_mul]

theorem diag_right (d : ι → ℝ) (x : Op ι) (i j : ι) :
    mul x (diagonal d) i j = x i j * ↑(d j) := by
  simp [mul,diagonal,mul_ite]

theorem diag_sq (d : ι → ℝ) :
    mul (diagonal d) (diagonal d) = diagonal (fun i => (d i)^2) := by
  funext i j
  rw [diag_left]
  by_cases h : i = j <;> simp [diagonal,h,pow_two]

theorem shared_entry (d : ι → ℝ) (ρ : Op ι) (i j : ι) :
    dissipator (diagonal d) ρ i j = -((d i-d j : ℝ)^2 : ℝ) * ρ i j / (2:ℂ) := by
  unfold dissipator
  rw [adj_diagonal,diag_right,diag_left,diag_sq,diag_left,diag_right]
  push_cast
  ring

theorem unit_left (a b : ι) (x : Op ι) (i j : ι) :
    mul (unitOp a b) x i j = if i=a then x b j else 0 := by
  by_cases h : i=a <;> simp [mul,unitOp,h,ite_mul]

theorem unit_right (a b : ι) (x : Op ι) (i j : ι) :
    mul x (unitOp a b) i j = if j=b then x i a else 0 := by
  by_cases h : j=b <;> simp [mul,unitOp,h,mul_ite]

theorem unit_sq (a b : ι) : mul (unitOp b a) (unitOp a b) = unitOp b b := by
  funext i j
  rw [unit_left]
  simp [unitOp]

theorem unit_entry (s t : ι) (ρ : Op ι) (i j : ι) :
    dissipator (unitOp t s) ρ i j =
    (if i=t ∧ j=t then ρ s s else 0) -
      ((if i=s then ρ i j else 0)+(if j=s then ρ i j else 0))/2 := by
  unfold dissipator
  rw [adj_unit,unit_sq,unit_right,unit_left,unit_left,unit_right]
  by_cases hi : i=t <;> by_cases hj : j=t <;>
    by_cases h : i=s <;> by_cases k : j=s <;> simp_all

end Op
end Thermal

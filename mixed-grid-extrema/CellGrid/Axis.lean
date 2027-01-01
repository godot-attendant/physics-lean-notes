module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

/-! Norm transfer from two endpoints or three symmetric nodes. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

def Linear (F : ℝ → ℝ) := ∃ a b : ℝ, ∀ x, F x = a+b*x
def Quad (F : ℝ → ℝ) := ∃ a b c : ℝ, ∀ x, F x = a+b*x+c*x^2
def Ends (s x : ℝ) := x=s ∨ x= -s
def Nodes (s x : ℝ) := x=0 ∨ Ends s x
def shape (t : ℝ) := if t ≤ 1 then 1+t-t^2 else 2*t^2-1

def Transfer (P : (ℝ → ℝ) → Prop) (N : ℝ → Prop) (E : ℝ → ℝ) :=
  ∀ F, P F → ∀ M : ℝ, 0 ≤ M → (∀ y, N y → |F y| ≤ M) →
    ∀ x : ℝ, |x| ≤ 1 → |F x| ≤ E x * M

theorem shape_bound (ht : 0 ≤ t) (h : t ≤ 1) : 1 ≤ shape t ∧ shape t ≤ 5/4 := by
  rw [shape,ite_eq_left h]
  exact ⟨by nlinarith,by nlinarith [sq_nonneg (t-1/2)]⟩

theorem shape_pos (ht : 0 ≤ t) : 0 ≤ shape t := by
  rcases le_total t 1 with h|h
  · exact zero_le_one.trans (shape_bound ht h).1
  rcases h.eq_or_lt with e|e
  · rw [←e];norm_num [shape]
  rw [shape,ite_eq_right (not_le.mpr e)]
  nlinarith

theorem linear_id {F : ℝ → ℝ} (h : Linear F) (s t : ℝ) :
    F (s*t)=(1-t)/2*F (-s)+(1+t)/2*F s := by
  obtain ⟨a,b,h⟩ := h
  simp only [h]
  ring

theorem quad_id {F : ℝ → ℝ} (h : Quad F) (s t : ℝ) :
    F (s*t)=t*(t-1)/2*F (-s)+(1-t^2)*F 0+t*(t+1)/2*F s := by
  obtain ⟨a,b,c,h⟩ := h
  simp only [h]
  ring

theorem two_coeff (t : ℝ) : |(1-t)/2| + |(1+t)/2| = max 1 |t| := by
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (by linarith : 0 ≤ 1+t)]
    rcases le_total t 1 with k|k
    · rw [abs_of_nonneg (by linarith),max_eq_left k];ring
    rw [abs_of_nonpos (by linarith),max_eq_right k];ring
  rw [abs_of_nonpos h,abs_of_nonneg (by linarith : 0 ≤ 1-t)]
  rcases le_total (-t) 1 with k|k
  · rw [abs_of_nonneg (by linarith),max_eq_left k];ring
  rw [abs_of_nonpos (by linarith),max_eq_right k];ring

theorem three_coeff (t : ℝ) :
    |t*(t-1)/2| + |1-t^2| + |t*(t+1)/2| = shape |t| := by
  have A : |t*(t-1)/2| + |t*(t+1)/2| = |t| * max 1 |t| := by
    rw [←two_coeff t, mul_add |t|,← abs_mul,← abs_mul t ((1+t)/2)]
    rw [show t*(t-1)/2= -(t*((1-t)/2)) by ring,abs_neg,
      show t*(t+1)/2=t*((1+t)/2) by ring]
  rw [add_right_comm, A,←sq_abs t]
  rcases le_or_gt |t| 1 with h|h
  · rw [shape,ite_eq_left h,max_eq_left h,abs_of_nonneg (by nlinarith [abs_nonneg t] : 0 ≤ 1-|t|^2)]
    ring
  rw [shape,ite_eq_right (not_le.mpr h),max_eq_right h.le,abs_of_nonpos (by nlinarith : 1-|t|^2 ≤ 0)]
  ring

end CellGrid

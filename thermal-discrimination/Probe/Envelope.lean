module

public import Probe.Channel
public import Probe.Alone

/-! Each energy input contributes at most one affine strategy beyond the prior bias. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

def row (u v r : ℝ) := |bias r-lin u v r|+|lin u v r|
def strategy (u v r : ℝ) :=
  if u ≤ v then bias r-2*lin u v r else 2*lin u v r-bias r

def Unit (r : ℝ) := r ∈ Set.Icc (0:ℝ) 1
def Straight (g : ℝ → ℝ) := ∀ (p q x y : ℝ), Split x y →
  g (x*p+y*q) = x*g p + y*g q

theorem row_abs (u v r : ℝ) :
    row u v r = max |bias r| |bias r-2*lin u v r| := by
  unfold row
  rw [← axes,sub_add_cancel,show bias r-lin u v r-lin u v r=bias r-2*lin u v r by ring]

theorem strategy_straight (u v : ℝ) : Straight (strategy u v) := by
  intro p q x y k
  have t : y=1-x := by linarith only [k.total]
  rw [t]
  unfold strategy bias lin
  split <;> ring

theorem lin_slope (w : u ≤ v) (e : Unit r) : lin u v r ≤ bias r*u := by
  unfold lin bias
  linarith only [mul_nonneg (sub_nonneg.mpr e.2) (sub_nonneg.mpr w)]

theorem lin_reverse (w : v ≤ u) (e : Unit r) : bias r*v ≤ lin u v r := by
  unfold lin bias
  linarith only [mul_nonneg e.1 (sub_nonneg.mpr w)]

theorem domination (p : Unit u) (q : Unit v) (e : Unit r) :
    row u v r = max |bias r| (strategy u v r) := by
  rw [row_abs,strategy]
  split
  · rename_i k
    have h : -(bias r-2*lin u v r) ≤ |bias r| := by
      have t := lin_slope k e
      rcases le_total 0 (bias r) with z|z
      · rw [abs_of_nonneg z]
        linarith only [t,mul_le_of_le_one_right z p.2]
      · rw [abs_of_nonpos z]
        linarith only [t,mul_nonpos_of_nonpos_of_nonneg z p.1]
    rw [show |bias r-2*lin u v r| = max (bias r-2*lin u v r) (-(bias r-2*lin u v r)) from abs_eq_max_neg,← max_assoc,
      max_eq_left (le_max_of_le_left h)]
  · rename_i k
    have h : bias r-2*lin u v r ≤ |bias r| := by
      have t := lin_reverse (le_of_not_ge k) e
      rcases le_total 0 (bias r) with z|z
      · rw [abs_of_nonneg z]
        linarith only [t,mul_nonneg z q.1]
      · rw [abs_of_nonpos z]
        linarith only [t,mul_nonpos_of_nonpos_of_nonneg z (sub_nonneg.mpr q.2)]
    rw [show |bias r-2*lin u v r| = max (bias r-2*lin u v r) (-(bias r-2*lin u v r)) from abs_eq_max_neg,← max_assoc,max_eq_left h,neg_sub]

theorem row_between (w : lin u v r ≤ lin a b r ∧ lin a b r ≤ 0 ∨
    0 ≤ lin a b r ∧ lin a b r ≤ lin u v r) : row a b r ≤ row u v r := by
  rw [row_abs,row_abs]
  refine max_le (le_max_left _ _) (abs_le.mpr ⟨?_,?_⟩)
  all_goals
    have m : |bias r| ≤ max |bias r| |bias r-2*lin u v r| := le_max_left _ _
    have n : |bias r-2*lin u v r| ≤ max |bias r| |bias r-2*lin u v r| := le_max_right _ _
    rcases w with k|k <;> linarith only [(abs_le.mp m).1,(abs_le.mp m).2,
      (abs_le.mp n).1,(abs_le.mp n).2,k.1,k.2]

theorem dominant_row (ha : 0 ≤ a+b) (w : a+b ≤ u+v)
    (f : lin a b t = 0) (g : lin u v t = 0) (r : ℝ) : row a b r ≤ row u v r := by
  apply row_between
  unfold lin at *
  rcases le_total r t with h|h
  · left
    constructor <;> linarith only [f,g,mul_le_mul_of_nonpos_right w
      (sub_nonpos.mpr h),mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ha]
  · right
    constructor <;> linarith only [f,g,mul_le_mul_of_nonneg_right w
      (sub_nonneg.mpr h),mul_nonneg (sub_nonneg.mpr h) ha]

end Probe

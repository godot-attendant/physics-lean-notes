module

public import CellGrid.Axis

/-! Extremal one-dimensional factors on the two rules. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

structure Peak (P : (ℝ → ℝ) → Prop) (G L : ℝ → Prop) (K : ℝ) where
  f : ℝ → ℝ
  kp : 0 < K
  scales : ∀ t : ℝ, P (fun x => t*f x)
  gp : ∀ x, G x → |f x| ≤ 1
  lp : ∀ x, L x → |f x| ≤ K
  endpt : f 1=K

def firstPeak (hs : 0 < s) : Peak Linear (Ends s) (Ends 1) (1/s) where
  f x := x/s
  kp := by positivity
  scales t := ⟨0,t/s,fun x => by ring⟩
  gp x hx := by rcases hx with rfl|rfl <;> simp [hs.ne']
  lp x hx := by rcases hx with rfl|rfl <;> simp [abs_div,abs_of_pos hs]
  endpt := rfl

def secondPeak (hq : s^2=3/5) : Peak Quad (Nodes s) (Nodes 1) (7/3) where
  f x := 10/3*x^2-1
  kp := by norm_num
  scales t := ⟨-t,0,t*(10/3),fun x => by ring⟩
  gp x hx := by
    rcases hx with h|h|h <;> rw [h] <;> norm_num [hq]
  lp x hx := by
    rcases hx with h|h|h <;> rw [h] <;> norm_num
  endpt := by norm_num

end CellGrid

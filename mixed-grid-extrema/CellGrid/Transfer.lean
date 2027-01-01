module

public import CellGrid.Axis

/-! Paired axis factors for the two supported degrees. -/

@[expose] public section

noncomputable section
namespace CellGrid

variable {a b c d x y z w u v h r s t f g p q l j k m n A B C D L H U V W : ℝ}

theorem linear_transfer (hs : 0 < s) : Transfer Linear (Ends s) (fun x => max 1 (|x|/s)) := by
  intro F h M _ b x _
  have f := linear_id h s (x/s)
  rw [mul_div_cancel₀ _ hs.ne'] at f
  dsimp only
  rw [f,←show |x/s|=|x|/s by rw [abs_div,abs_of_pos hs],←two_coeff,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul _ (F s)]
  exact add_le_add (mul_le_mul_of_nonneg_left (b _ (.inr rfl)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (b _ (.inl rfl)) (abs_nonneg _))

theorem quad_transfer (hs : 0 < s) : Transfer Quad (Nodes s) (fun x => shape (|x|/s)) := by
  intro F h M _ b x _
  have f := quad_id h s (x/s)
  rw [mul_div_cancel₀ _ hs.ne'] at f
  dsimp only
  rw [f,←show |x/s|=|x|/s by rw [abs_div,abs_of_pos hs],←three_coeff,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b _ (.inr (.inr rfl))) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b _ (.inl rfl)) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (b _ (.inr (.inl rfl))) (abs_nonneg _)

structure Grid (P : (ℝ → ℝ) → Prop) (G L : ℝ → Prop) (K : ℝ) where
  g : ℝ → ℝ
  l : ℝ → ℝ
  g0 : ∀ x, 0 ≤ g x
  l0 : ∀ x, 0 ≤ l x
  gauss : Transfer P G g
  lobatto : Transfer P L l
  bound : ∀ x, |x| ≤ 1 → g x ≤ K
  paired : ∀ x, |x| ≤ 1 → g x*l x ≤ K

theorem shape_product (ht : 0 ≤ t) (h : t ≤ 1) :
    (10/3*t^2-1)*shape t ≤ 7/3 := by
  rw [shape,ite_eq_left h]
  have j : 0 ≤ 10+13*t-10*t^3 := by
    have k : t^2 ≤ 1 := by nlinarith
    nlinarith only [ht,mul_le_mul_of_nonneg_left k ht]
  linarith only [mul_nonneg (sub_nonneg.mpr h) j]

theorem sharp_axis (hs : 0 < s) (hq : s^2 = 3/5) (ht : 0 ≤ t) (h : t ≤ 1) :
    shape (t/s) ≤ 7/3 ∧ shape (t/s)*shape t ≤ 7/3 := by
  rcases le_or_gt (t/s) 1 with e|e
  · have l := (shape_bound (div_nonneg ht hs.le) e).2
    have u := mul_le_mul l (shape_bound ht h).2 (shape_pos ht) (by norm_num)
    exact ⟨by linarith,by linarith⟩
  have eq : shape (t/s)=10/3*t^2-1 := by
    rw [shape,ite_eq_right (not_le.mpr e),div_pow,hq]
    ring
  rw [eq]
  exact ⟨by nlinarith,shape_product ht h⟩

def secondGrid (hs : 0 < s) (hq : s^2 = 3/5) : Grid Quad (Nodes s) (Nodes 1) (7/3) where
  g x := shape (|x|/s)
  l x := shape (|x|/1)
  g0 _ := shape_pos (div_nonneg (abs_nonneg _) hs.le)
  l0 _ := shape_pos (by positivity)
  gauss := quad_transfer hs
  lobatto := quad_transfer one_pos
  bound x h := (sharp_axis hs hq (abs_nonneg x) h).1
  paired x h := by simpa only [div_one] using (sharp_axis hs hq (abs_nonneg x) h).2

def firstGrid (hs : 0 < s) (hq : s ≤ 1) : Grid Linear (Ends s) (Ends 1) (1/s) where
  g x := max 1 (|x|/s)
  l x := max 1 (|x|/1)
  g0 _ := zero_le_one.trans (le_max_left _ _)
  l0 _ := zero_le_one.trans (le_max_left _ _)
  gauss := linear_transfer hs
  lobatto := linear_transfer one_pos
  bound _ h := max_le ((le_div_iff₀ hs).mpr (by simpa using hq)) (div_le_div_of_nonneg_right h hs.le)
  paired _ h := by
    rw [div_one,max_eq_left h,mul_one]
    exact max_le ((le_div_iff₀ hs).mpr (by simpa using hq)) (div_le_div_of_nonneg_right h hs.le)

end CellGrid

module

public import Sky.Basic

/-! An entrywise radius for independent clips of the sum and difference coordinates. -/

@[expose] public section

noncomputable section
namespace Sky

variable {a b c d x y z u v h r s t J : ℝ} {A B K : ℝ → ℝ} {m n i j : ℕ}

def excess (a x : ℝ) := max 0 (|x|-a)

def clip (a x : ℝ) := min a (max (-a) x)

theorem clip_ok (h : 0 ≤ a) (x : ℝ) : |clip a x| ≤ a := by
  exact abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem excess_lower (e : |y| ≤ a) (x : ℝ) : excess a x ≤ |y-x| := by
  apply max_le (abs_nonneg _)
  have p := abs_add_le (x-y) y
  rw [sub_add_cancel,abs_sub_comm] at p
  linarith only [p,e]

theorem clip_error (h : 0 ≤ a) (x : ℝ) : |clip a x-x| = excess a x := by
  refine le_antisymm ?_ (excess_lower (clip_ok h x) x)
  unfold clip excess
  rcases le_total x (-a) with v|v
  · rw [max_eq_left v,min_eq_right (by linarith : -a ≤ a),
      abs_of_nonneg (by linarith : 0 ≤ -a-x),abs_of_nonpos (by linarith : x ≤ 0)]
    exact le_max_of_le_right (by linarith)
  · rw [max_eq_right v]
    rcases le_total a x with u|u
    · rw [min_eq_left u,abs_of_nonpos (by linarith : a-x ≤ 0),
        abs_of_nonneg (h.trans u)]
      exact le_max_of_le_right (by linarith)
    · rw [min_eq_right u,sub_self,abs_zero]
      exact le_max_left _ _

theorem diamond (x y : ℝ) : |x+y|+|x-y|=2*max |x| |y| := by
  rcases le_total |x| |y| with p|p
  · rw [max_eq_right p]
    rcases le_total 0 y with v|v
    · rw [abs_of_nonneg v] at p ⊢
      obtain ⟨e,f⟩ := abs_le.mp p
      rw [abs_of_nonneg (by linarith : 0 ≤ x+y),abs_of_nonpos (by linarith : x-y ≤ 0)]
      ring
    · rw [abs_of_nonpos v] at p ⊢
      obtain ⟨e,f⟩ := abs_le.mp p
      rw [abs_of_nonpos (by linarith : x+y ≤ 0),abs_of_nonneg (by linarith : 0 ≤ x-y)]
      ring
  · rw [max_eq_left p]
    rcases le_total 0 x with v|v
    · rw [abs_of_nonneg v] at p ⊢
      obtain ⟨e,f⟩ := abs_le.mp p
      rw [abs_of_nonneg (by linarith : 0 ≤ x+y),abs_of_nonneg (by linarith : 0 ≤ x-y)]
      ring
    · rw [abs_of_nonpos v] at p ⊢
      obtain ⟨e,f⟩ := abs_le.mp p
      rw [abs_of_nonpos (by linarith : x+y ≤ 0),abs_of_nonpos (by linarith : x-y ≤ 0)]
      ring

theorem mean_error (e : |x-a| ≤ h) (f : |y-a| ≤ h) : |(x+y)/2-a| ≤ h := by
  obtain ⟨e1,e2⟩ := abs_le.mp e
  obtain ⟨f1,f2⟩ := abs_le.mp f
  exact abs_le.mpr ⟨by linarith only [e1,f1],by linarith only [e2,f2]⟩

end Sky

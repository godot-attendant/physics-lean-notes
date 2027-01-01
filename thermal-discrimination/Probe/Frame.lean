module

public import Probe.Drift
public import Probe.Contacts

/-! Physical unit bounds for the fixed-population problem and arbitrary classical flags. -/

@[expose] public section

noncomputable section
namespace Probe

variable {a b c d x y z u v h r s t l m k p q g j A B C D U V : ℝ}

variable {P Q : Process}

theorem Split.xle (f : Split x y) : x ≤ 1 := by linarith only [f.total,f.right]
theorem Split.yle (f : Split x y) : y ≤ 1 := f.swap.xle

theorem bayes_cap (e : Law P) (f : Law Q) (u : Unit r) : bayes P Q r ≤ 1 := by
  have h := bayes_convex P Q 1 0 (show Split r (1-r) from
    ⟨u.1,sub_nonneg.mpr u.2,by ring⟩)
  simpa [extreme_one e,extreme_zero f] using h

structure Frame (a b c d g : ℝ) : Prop where
  left : |a| ≤ 1
  right : |d| ≤ 1
  amp : curvature a d g ≤ 1
  top : ∀ x y, Split x y → assist a b c d g x y ≤ 1

theorem experiment_frame (e : Law P) (f : Law Q) (u : Unit r) :
    Frame (aa P Q r) (bb P Q r) (cc P Q r) (dd P Q r) ‖zz P Q r‖ := by
  have k {P : Process} (w : Law P) : Close 0 P P := by refine ⟨w,w,?_,?_,?_⟩ <;> simp [Near]
  obtain ⟨s,_,_,t⟩ := pop_error (k e) (k f) u
  have v := (zz_close (k e) (k f) u).l
  rw [abs_of_nonneg (norm_nonneg _)] at v
  refine ⟨s.l,t.l,max_le zero_le_one ?_,fun x y h => ((settled _ _ _ _ _).1 x y h).trans
    (bayes_cap e f u)⟩
  apply le_trans (sub_le_self _ (le_max_right _ _))
  simpa using pow_le_pow_left₀ (norm_nonneg _) v 2

def transfer (b c x y : ℝ) := |b| *x+|c| *y

def arc (a d g x y : ℝ) := root |a| |d| (curvature a d g) x y

theorem Split.transfer_nonneg (f : Split x y) (b c : ℝ) : 0 ≤ transfer b c x y :=
  add_nonneg (mul_nonneg (abs_nonneg _) f.left) (mul_nonneg (abs_nonneg _) f.right)

theorem Split.transfer_bound (f : Split x y) (b c : ℝ) :
    (|b|+|c|)*(x*y) ≤ transfer b c x y := by
  unfold transfer
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right f.left f.yle) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left f.right f.xle) (abs_nonneg _))

theorem arc_pos (a d g x y : ℝ) : 0 ≤ arc a d g x y := root_pos _ _ _ _ _

theorem Frame.bounds (k : Frame a b c d g) (f : Split x y) :
    transfer b c x y ≤ 1 ∧ arc a d g x y ≤ 1 := by
  have h : transfer b c x y+arc a d g x y ≤ 1 := k.top _ _ f
  exact ⟨(le_add_of_nonneg_right (arc_pos _ _ _ _ _)).trans h,
    (le_add_of_nonneg_left (f.transfer_nonneg b c)).trans h⟩

theorem arc_square (f : Split x y) (a d g : ℝ) :
    (arc a d g x y)^2 = (|a| *x+|d| *y)^2+4*curvature a d g*x*y :=
  root_sq f (curvature_pos _ _ _) _ _

theorem arc_live (p : 0 < curvature a d g) (u : 0 < x) (v : 0 < y) :
    0 < arc a d g x y := by
  unfold arc root
  positivity

end Probe
